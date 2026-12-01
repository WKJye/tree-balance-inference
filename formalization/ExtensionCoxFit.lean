import ExtensionCohortBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! E07-4. Breslow partial likelihood from event and censoring times in an
arbitrary finite cohort, one covariate and no delayed entry. -/
namespace TreeInference.Cohort.Cox
open Finset Filter Set
noncomputable section

structure Data (ι : Type*) where
  patients : Finset ι
  time : ι→ℝ
  died : ι→Bool
  x : ι→ℝ

def failures {ι} (d : Data ι) := d.patients.filter (fun i => d.died i)
def risk {ι} (d : Data ι) (i : ι) := d.patients.filter (fun j => d.time i ≤ d.time j)

theorem event_in_risk {ι} (d : Data ι) {i : ι} (hi : i∈failures d) : i∈risk d i :=
  mem_filter.mpr ⟨(mem_filter.mp hi).1, le_rfl⟩

def Z {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) := ∑ j∈R,Real.exp (b*x j)
def moment {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) := ∑ j∈R,x j*Real.exp (b*x j)
def mean {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) := moment R x b/Z R x b
def variance {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) :=
  (∑ j∈R,(x j-mean R x b)^2*Real.exp (b*x j))/Z R x b

def likelihood {ι} (d : Data ι) (b : ℝ) :=
  ∑i∈failures d,(b*d.x i-Real.log (Z (risk d i) d.x b))
def score {ι} (d : Data ι) (b : ℝ) :=
  ∑i∈failures d,(d.x i-mean (risk d i) d.x b)

theorem Zpos {ι} (R : Finset ι) (hR : R.Nonempty) (x : ι→ℝ) (b : ℝ) : 0<Z R x b :=
  sum_pos (fun _ _ => Real.exp_pos _) hR

private theorem exp_deriv (v b : ℝ) : HasDerivAt (fun t => Real.exp (t*v)) (v*Real.exp (b*v)) b := by
  simpa [mul_comm] using ((hasDerivAt_id b).mul_const v).exp

theorem Z_deriv {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) : HasDerivAt (Z R x) (moment R x b) b :=
  HasDerivAt.sum (fun j _ => exp_deriv (x j) b)

theorem likelihood_deriv {ι} (d : Data ι) (b : ℝ) : HasDerivAt (likelihood d) (score d b) b := by
  apply HasDerivAt.sum
  intro i hi
  have h := (Z_deriv (risk d i) d.x b).log (Zpos _ ⟨i,event_in_risk d hi⟩ _ _).ne'
  simpa [mean] using (((hasDerivAt_id b).mul_const (d.x i)).sub h)

theorem mean_deriv {ι} (R : Finset ι) (hR : R.Nonempty) (x : ι→ℝ) (b : ℝ) :
    HasDerivAt (mean R x) (variance R x b) b := by
  let s := ∑ j∈R,(x j)^2*Real.exp (b*x j)
  have hm : HasDerivAt (moment R x) s b := by
    apply HasDerivAt.sum;intro j _
    convert (exp_deriv (x j) b).const_mul (x j) using 1;ring
  have pos := Zpos R hR x b
  have h := hm.div (Z_deriv R x b) pos.ne'
  have alg : (∑ j∈R,(x j-mean R x b)^2*Real.exp (b*x j)) =
      s-(2*mean R x b)*moment R x b+(mean R x b)^2*Z R x b := by
    dsimp only [s,moment,Z]
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro j _;ring
  have eq : variance R x b=(s*Z R x b-moment R x b*moment R x b)/(Z R x b)^2 := by
    unfold variance;rw [alg];unfold mean;field_simp [pos.ne'];ring
  rw [eq];exact h

theorem variance_nonneg {ι} (R : Finset ι) (hR : R.Nonempty) (x : ι→ℝ) (b : ℝ) :
    0≤variance R x b :=
  div_nonneg (sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) (Zpos _ hR _ _).le

theorem variance_pos {ι} (R : Finset ι) (x : ι→ℝ) (b : ℝ) (i j : ι)
    (hi : i∈R) (hj : j∈R) (hne : x i≠x j) : 0<variance R x b := by
  apply div_pos _ (Zpos _ ⟨i,hi⟩ _ _)
  apply sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  by_cases he : x i=mean R x b
  · have h : x j≠mean R x b := fun hh => hne (he.trans hh.symm)
    exact ⟨j,hj,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (Real.exp_pos _)⟩
  · exact ⟨i,hi,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (Real.exp_pos _)⟩

theorem score_deriv {ι} (d : Data ι) (b : ℝ) :
    HasDerivAt (score d) (-(∑i∈failures d,variance (risk d i) d.x b)) b := by
  rw [←sum_neg_distrib]
  apply HasDerivAt.sum
  intro i hi
  exact (mean_deriv (risk d i) ⟨i,event_in_risk d hi⟩ d.x b).const_sub _

def Flat {ι} (d : Data ι) := ∀i∈failures d,∀j∈risk d i,d.x i=d.x j
def AllMax {ι} (d : Data ι) := ∀i∈failures d,∀j∈risk d i,d.x j≤d.x i
def AllMin {ι} (d : Data ι) := ∀i∈failures d,∀j∈risk d i,d.x i≤d.x j

theorem strict_score {ι} (d : Data ι) (hn : ¬ Flat d) : StrictAnti (score d) := by
  unfold Flat at hn
  push_neg at hn
  obtain ⟨i,hi,j,hj,he⟩ := hn
  apply strictAnti_of_deriv_neg;intro b
  rw [(score_deriv _ _).deriv,neg_lt_zero]
  exact sum_pos' (fun k hk => variance_nonneg _ ⟨k,event_in_risk d hk⟩ _ _)
    ⟨i,hi,variance_pos _ _ _ i j (event_in_risk d hi) hj he⟩

private theorem convex_mean {ι} (R : Finset ι) (hR : R.Nonempty) (x : ι→ℝ) (b u : ℝ)
    (h : ∀i∈R,x i≤u) : mean R x b≤u := by
  apply (div_le_iff₀ (Zpos R hR x b)).mpr
  unfold moment Z;rw [mul_sum]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h i hi) (Real.exp_pos _).le)

private theorem concave_mean {ι} (R : Finset ι) (hR : R.Nonempty) (x : ι→ℝ) (b u : ℝ)
    (h : ∀i∈R,u≤x i) : u≤mean R x b := by
  apply (le_div_iff₀ (Zpos R hR x b)).mpr
  unfold moment Z;rw [mul_sum]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h i hi) (Real.exp_pos _).le)

theorem flat_likelihood {ι} (d : Data ι) (h : Flat d) (s t : ℝ) :
    score d s=0 ∧ likelihood d s=likelihood d t := by
  have hz (b : ℝ) : score d b=0 := by
    apply sum_eq_zero;intro i hi
    have nn : (risk d i).Nonempty := ⟨i,event_in_risk d hi⟩
    exact sub_eq_zero.mpr (le_antisymm (concave_mean _ nn _ _ _ (fun j hj => (h i hi j hj).le))
      (convex_mean _ nn _ _ _ (fun j hj => (h i hi j hj).ge)))
  exact ⟨hz s,is_const_of_deriv_eq_zero (fun b => (likelihood_deriv d b).differentiableAt)
    (fun b => (likelihood_deriv _ _).deriv.trans (hz b)) s t⟩

/-- Ties and censoring at an event time are retained in its risk set. The
likelihood is strictly monotone and has no finite maximizer in either
separation case, provided at least one risk set varies. -/
theorem upper_separation {ι} (d : Data ι) (hn : ¬ Flat d) (h : AllMax d) :
    (∀b,0<score d b) ∧ StrictMono (likelihood d) := by
  have h0 (b) : 0≤score d b := sum_nonneg (fun i hi => sub_nonneg.mpr
    (convex_mean _ ⟨i,event_in_risk d hi⟩ _ _ _ (h i hi)))
  have hpos (b : ℝ) : 0<score d b := (h0 (b+1)).trans_lt (strict_score d hn (lt_add_one b))
  exact ⟨hpos,strictMono_of_deriv_pos (fun b => (likelihood_deriv _ _).deriv.symm ▸ hpos b)⟩

theorem lower_separation {ι} (d : Data ι) (hn : ¬ Flat d) (h : AllMin d) :
    (∀b,score d b<0) ∧ StrictAnti (likelihood d) := by
  have h0 (b) : score d b≤0 := sum_nonpos (fun i hi => sub_nonpos.mpr
    (concave_mean _ ⟨i,event_in_risk d hi⟩ _ _ _ (h i hi)))
  have hneg (b : ℝ) : score d b<0 := (strict_score d hn (sub_one_lt b)).trans_le (h0 (b-1))
  exact ⟨hneg,strictAnti_of_deriv_neg (fun b => (likelihood_deriv _ _).deriv.symm ▸ hneg b)⟩

private theorem log_dominates {ι} (d : Data ι) (i j : ι) (hj : j∈risk d i) (b : ℝ) :
    b*d.x j≤Real.log (Z (risk d i) d.x b) := by
  have H : Real.exp (b*d.x j)≤Z (risk d i) d.x b :=
    single_le_sum (fun k _ => (Real.exp_pos (b*d.x k)).le) hj
  simpa using Real.log_le_log (Real.exp_pos _) H

/-- Any single event comparison gives a global linear upper bound for the
full likelihood since every other event contribution is nonpositive. -/
theorem likelihood_upper {ι} (d : Data ι) {i j : ι} (hi : i∈failures d) (hj : j∈risk d i) (b : ℝ) :
    likelihood d b ≤ b*(d.x i-d.x j) := by
  classical
  let f k := b*d.x k-Real.log (Z (risk d k) d.x b)
  have he : ∑k∈(failures d).erase i,f k≤0 := sum_nonpos (fun k hk =>
    sub_nonpos.mpr (log_dominates d k k (event_in_risk d (mem_of_mem_erase hk)) b))
  change ∑k∈failures d,f k≤_
  rw [←sum_erase_add _ f hi]
  have bound : f i≤b*(d.x i-d.x j) := by
    dsimp [f];rw [mul_sub];linarith [log_dominates d i j hj b]
  linarith

private theorem global_max_score {ι} (d : Data ι) (b : ℝ) (h : ∀t,likelihood d t≤likelihood d b) :
    score d b=0 := by
  have localMax : IsLocalMax (likelihood d) b := Filter.Eventually.of_forall h
  exact (likelihood_deriv _ _).deriv.symm.trans localMax.deriv_eq_zero

/-- If one event lies below a risk-set comparator and another lies above
one (possibly at the same tied time), the global maximum is finite. -/
theorem finite_fit {ι} (d : Data ι) (ha : ¬AllMax d) (hb : ¬AllMin d) :
    ∃b, score d b=0 ∧ (∀t,likelihood d t≤likelihood d b) ∧
      (∀t,score d t=0 → t=b) := by
  unfold AllMax at ha;unfold AllMin at hb
  push_neg at ha hb
  obtain ⟨i,hi,j,hj,hiLo⟩ := ha
  obtain ⟨k,hk,l,hl,hkHi⟩ := hb
  let v := d.x j-d.x i
  let w := d.x k-d.x l
  let c := |likelihood d 0|+1
  have hv : 0<v := sub_pos.mpr hiLo
  have hw : 0<w := sub_pos.mpr hkHi
  have hc : 0<c := by dsimp [c];positivity
  have cl : -c≤likelihood d 0 := by dsimp [c];linarith [neg_abs_le (likelihood d 0)]
  let a := -c/w
  let z := c/v
  have a0 : a≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  have z0 : 0≤z := div_nonneg hc.le hv.le
  have n0 : (0:ℝ)∈Icc a z := ⟨a0,z0⟩
  have ac : a*w = -c := div_mul_cancel₀ _ hw.ne'
  have zc : z*v = c := div_mul_cancel₀ _ hv.ne'
  have continuous : Continuous (likelihood d) := continuous_iff_continuousAt.mpr
    (fun b => (likelihood_deriv _ _).continuousAt)
  obtain ⟨b,_,best⟩ := isCompact_Icc.exists_isMaxOn ⟨0,n0⟩ continuous.continuousOn
  have maxall (t : ℝ) : likelihood d t≤likelihood d b := by
    by_cases lt : t<a
    · have H := likelihood_upper d hk hl t
      change likelihood d t≤t*w at H
      exact (H.trans ((mul_le_mul_of_nonneg_right lt.le hw.le).trans (ac.le.trans cl))).trans (best n0)
    by_cases rt : z<t
    · have H := likelihood_upper d hi hj t
      have G := mul_le_mul_of_nonneg_right rt.le hv.le
      have L : likelihood d t≤ -(t*v) := by simpa [v,neg_sub,←mul_neg] using H
      exact (L.trans ((neg_le_neg G).trans ((congrArg Neg.neg zc).le.trans cl))).trans (best n0)
    exact best ⟨le_of_not_gt lt,le_of_not_gt rt⟩
  have hz := global_max_score d b maxall
  have nonflat : ¬Flat d := fun h => hiLo.ne (h i hi j hj)
  exact ⟨b,hz,maxall,fun t ht => (strict_score d nonflat).injective (ht.trans hz.symm)⟩

theorem unique_root_iff {ι} (d : Data ι) :
    (∃!b,score d b=0) ↔ ¬AllMax d ∧ ¬AllMin d := by
  constructor
  · rintro ⟨b,hb,uniq⟩
    have nonflat : ¬Flat d := by
      intro h
      exact (lt_add_one b).ne' (uniq (b+1) (flat_likelihood d h (b+1) b).1)
    constructor
    · intro h;exact (upper_separation d nonflat h).1 b |>.ne' hb
    · intro h;exact (lower_separation d nonflat h).1 b |>.ne hb
  · rintro ⟨ha,hb⟩
    obtain ⟨b,hz,_,uniq⟩ := finite_fit d ha hb
    exact ⟨b,hz,uniq⟩

theorem unique_maximum_iff {ι} (d : Data ι) :
    (∃!b,∀t,likelihood d t≤likelihood d b) ↔ ¬AllMax d ∧ ¬AllMin d := by
  constructor
  · rintro ⟨b,best,unique⟩
    have nonflat : ¬Flat d := by
      intro h
      exact (lt_add_one b).ne' (unique (b+1) (fun t => (flat_likelihood d h t (b+1)).2.le))
    constructor
    · exact fun h => (not_le_of_gt ((upper_separation d nonflat h).2 (lt_add_one b))) (best (b+1))
    · exact fun h => (not_le_of_gt ((lower_separation d nonflat h).2 (sub_one_lt b))) (best (b-1))
  · rintro ⟨ha,hb⟩
    obtain ⟨b,_,best,uniq⟩ := finite_fit d ha hb
    exact ⟨b,best,fun t ht => uniq t (global_max_score d t ht)⟩

private theorem bounded_likelihood {ι} (d : Data ι) : BddAbove (Set.range (likelihood d)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨b,rfl⟩
  exact sum_nonpos (fun i hi => sub_nonpos.mpr (log_dominates d i i (event_in_risk d hi) b))

theorem upper_limit {ι} (d : Data ι) (hn : ¬Flat d) (h : AllMax d) :
    Tendsto (likelihood d) atTop (nhds (sSup (Set.range (likelihood d)))) :=
  tendsto_atTop_ciSup (upper_separation d hn h).2.monotone (bounded_likelihood d)

theorem lower_limit {ι} (d : Data ι) (hn : ¬Flat d) (h : AllMin d) :
    Tendsto (likelihood d) atBot (nhds (sSup (Set.range (likelihood d)))) :=
  tendsto_atBot_ciSup (lower_separation d hn h).2.antitone (bounded_likelihood d)

theorem score_direction {ι} (d : Data ι) (hn : ¬Flat d) (b t : ℝ) (hb : score d b=0) :
    (t<b ↔ 0<score d t) ∧ (b<t ↔ score d t<0) := by
  rw [←hb]
  have eq (u v : ℝ) : u<v ↔ score d v<score d u :=
    ⟨fun e => strict_score d hn e,fun e => lt_of_not_ge (fun h => (not_le_of_gt e) ((strict_score d hn).antitone h))⟩
  exact ⟨eq t b,eq b t⟩

/-- Certified strict endpoint signs imply existence, uniqueness and
containment of the fitted coefficient, all from the cohort score. -/
theorem bracket {ι} (d : Data ι) (a z : ℝ) (ha : 0<score d a) (hz : score d z<0) :
    ∃b, b∈Ioo a z ∧ score d b=0 ∧ (∀t,likelihood d t≤likelihood d b) ∧
      (∀t,score d t=0 → t=b) := by
  have hn : ¬Flat d := fun h => ha.ne' (flat_likelihood d h a z).1
  have hMax : ¬AllMax d := fun h => (not_le_of_gt hz) ((upper_separation d hn h).1 z).le
  have hMin : ¬AllMin d := fun h => (not_le_of_gt ha) ((lower_separation d hn h).1 a).le
  obtain ⟨b,hb,best,uniq⟩ := finite_fit d hMax hMin
  exact ⟨b,⟨((score_direction d hn b a hb).1).mpr ha,((score_direction d hn b z hb).2).mpr hz⟩,hb,best,uniq⟩

def weights {ι} [DecidableEq ι] (d : Data ι) :=
  coxWeights (fun k : failures d => risk d k.val) (fun k => {k.val})

/-- The actual cohort zero-score is the linear contrast whose sharp
independent-box bounds are calculated in the E07-4 endpoint theorem. -/
theorem score_zero {ι} [DecidableEq ι] [Fintype ι] (d : Data ι) :
    score d 0=contrast (weights d) d.x := by
  unfold weights
  rw [←cox_as_contrast]
  simp [score,mean,moment,Z,coxAtZero,div_eq_inv_mul,Finset.sum_coe_sort]
  rw [sum_attach _ d.x,sum_attach _ (fun i => ((risk d i).card:ℝ)⁻¹ * ∑j∈risk d i,d.x j)]

def setX {ι} (d : Data ι) (f : ι→ℝ) : Data ι := {d with x:=f}

theorem robust_direction {ι} [DecidableEq ι] [Fintype ι] (d : Data ι) (A : ι→Set ℝ)
    (hn : ∀i,(A i).Nonempty) (hl : ∀i,BddBelow (A i)) (hu : ∀i,BddAbove (A i))
    (f : ι→ℝ) (hf : f∈Set.pi Set.univ A) (varies : ¬Flat (setX d f))
    (b : ℝ) (fit : score (setX d f) b=0) :
    (0<contrast (weights d) (lowerCorner A (weights d)) → 0<b) ∧
    (contrast (weights d) (upperCorner A (weights d))<0 → b<0) := by
  have extrema := sharp_contrast A (weights d) hn hl hu
  have value : contrast (weights d) f∈(contrast (weights d)) '' Set.pi Set.univ A := ⟨f,hf,rfl⟩
  have z : score (setX d f) 0=contrast (weights d) f := score_zero (setX d f)
  have dir := score_direction (setX d f) varies b 0 fit
  rw [z] at dir
  exact ⟨fun H => dir.1.mpr (H.trans_le (extrema.1.1 value)),
    fun H => dir.2.mpr ((extrema.2.1 value).trans_lt H)⟩

namespace Five

def cohort (x : Fin 5→ℝ) : Data (Fin 5) where
  patients := univ
  time := fun i => if i=3 then 1 else 2
  died := fun i => decide (i=3)
  x := x

def low : Fin 5→ℝ := ![1/10,1/5,3/10,1/2,68/100]
def high : Fin 5→ℝ := ![1/4,35/100,48/100,65/100,4/5]
def allowed (x : Fin 5→ℝ) := ∀i,low i≤x i ∧ x i≤high i

theorem five_failures (x : Fin 5→ℝ) : failures (cohort x)={3} := by
  ext i;simp [failures,cohort]

theorem five_risk (x : Fin 5→ℝ) : risk (cohort x) 3=Finset.univ := by
  ext i
  simp only [risk,cohort,mem_filter,mem_univ,true_and,↓reduceIte,iff_true]
  split_ifs <;> norm_num

theorem zero_formula (x : Fin 5→ℝ) : score (cohort x) 0=(4*x 3-x 0-x 1-x 2-x 4)/5 := by
  simp only [score,five_failures,sum_singleton,five_risk]
  simp [mean,moment,Z,cohort,Fin.sum_univ_succ]
  ring

/-- Every allowable completion of the manuscript's synthetic five patients
has a strictly positive, unique finite maximizer. -/
theorem finite_positive (x : Fin 5→ℝ) (hx : allowed x) :
    score (cohort x) 0∈Set.Icc (3/125 : ℝ) (33/125) ∧
    ∃b, 0<b ∧ score (cohort x) b=0 ∧ (∀t,likelihood (cohort x) t≤likelihood (cohort x) b) ∧
      (∀t,score (cohort x) t=0 → t=b) := by
  have a := hx 0;have c := hx 1;have e := hx 2;have g := hx 3;have i := hx 4
  change 1/10≤x 0 ∧ x 0≤1/4 at a
  change 1/5≤x 1 ∧ x 1≤35/100 at c
  change 3/10≤x 2 ∧ x 2≤48/100 at e
  change 1/2≤x 3 ∧ x 3≤65/100 at g
  change 68/100≤x 4 ∧ x 4≤4/5 at i
  have bound : score (cohort x) 0∈Set.Icc (3/125 : ℝ) (33/125) := by
    rw [zero_formula];constructor <;> linarith
  have h3 : (3 : Fin 5)∈failures (cohort x) := by simp [five_failures]
  have hr (j : Fin 5) : j∈risk (cohort x) 3 := by simp [five_risk]
  have hM : ¬AllMax (cohort x) := fun h => (not_le_of_gt (show x 3<x 4 by linarith)) (h 3 h3 4 (hr 4))
  have hm : ¬AllMin (cohort x) := fun h => (not_le_of_gt (show x 0<x 3 by linarith)) (h 3 h3 0 (hr 0))
  have nonflat : ¬Flat (cohort x) := fun h => hM (fun j hj k hk => (h j hj k hk).ge)
  obtain ⟨b,hb,best,uni⟩ := finite_fit _ hM hm
  exact ⟨bound,b,(score_direction _ nonflat b 0 hb).1.mpr ((by norm_num : (0:ℝ)<3/125).trans_le bound.1),hb,best,uni⟩

/-- The two score bounds are attained by opposite allowed endpoint choices. -/
theorem zero_endpoints :
    (∃x,allowed x ∧ score (cohort x) 0=3/125) ∧ (∃x,allowed x ∧ score (cohort x) 0=33/125) := by
  constructor
  · refine ⟨![1/4,35/100,48/100,1/2,4/5],?_,?_⟩
    · intro i;fin_cases i <;> norm_num [low,high]
    · rw [zero_formula];change ((4*(1/2)-1/4-35/100-48/100-4/5)/5:ℝ)=_;norm_num
  · refine ⟨![1/10,1/5,3/10,65/100,68/100],?_,?_⟩
    · intro i;fin_cases i <;> norm_num [low,high]
    · rw [zero_formula];change ((4*(65/100)-1/10-1/5-3/10-68/100)/5:ℝ)=_;norm_num

end Five
end
end TreeInference.Cohort.Cox
