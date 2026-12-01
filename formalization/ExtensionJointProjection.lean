import ExtensionHiddenAtom
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Order.MonotoneConvergence

/-! E07-3. Joint feasible-set projection, including data-dependent reports,
nested caps on the number of missing labels, and finite truncation certificates. -/
namespace TreeInference.JointProjection
open Set Filter MeasureTheory
noncomputable section

structure TreeModel where
  nodes : Finset Addressed.Address
  length : Addressed.Address → ℝ
  positive : ∀e,e≠[]→0<length e
  mass : Addressed.Address → ℝ

def TreeModel.balance (t : TreeModel) := Addressed.score t.nodes t.length t.positive t.mass

structure Candidate where
  full : TreeModel
  survivor : TreeModel

def Candidate.targets (c : Candidate) (reported : ℝ) :=
  (c.full.balance,c.full.balance-reported,c.full.balance-c.survivor.balance)

def hull (a : Set ℝ) := Icc (sInf a) (sSup a)

/-- The sharp closed interval also covers endpoints that the admissible
parameters can only approach. -/
theorem least_interval (a : Set ℝ) (ha : a.Nonempty) (hl : BddBelow a) (hu : BddAbove a) :
    a ⊆ hull a ∧ ∀l u : ℝ, a⊆Icc l u → hull a⊆Icc l u := by
  constructor
  · exact fun x hx => ⟨csInf_le hl hx,le_csSup hu hx⟩
  · intro l u h x hx
    exact ⟨(le_csInf ha (fun y hy => (h hy).1)).trans hx.1,
      hx.2.trans (csSup_le ha (fun y hy => (h hy).2))⟩

/-- An exact threshold oracle tests strict feasibility without assuming that
either endpoint is attained. -/
theorem threshold_queries {θ} (C : Set θ) (G : θ→ℝ) (hn : C.Nonempty)
    (hl : BddBelow (G '' C)) (hu : BddAbove (G '' C)) (r : ℝ) :
    (sInf (G '' C)<r ↔ ∃ t∈C,G t<r) ∧ (r<sSup (G '' C) ↔ ∃ t∈C,r<G t) := by
  constructor
  · constructor
    · intro h;by_contra hc
      exact (not_le_of_gt h) (le_csInf (hn.image G) (by rintro _ ⟨t,ht,rfl⟩;exact le_of_not_gt (fun hh => hc ⟨t,ht,hh⟩)))
    · rintro ⟨t,ht,hr⟩;exact (csInf_le hl ⟨t,ht,rfl⟩).trans_lt hr
  · constructor
    · intro h;by_contra hc
      exact (not_le_of_gt h) (csSup_le (hn.image G) (by rintro _ ⟨t,ht,rfl⟩;exact le_of_not_gt (fun hh => hc ⟨t,ht,hh⟩)))
    · rintro ⟨t,ht,hr⟩;exact hr.trans_le (le_csSup hu ⟨t,ht,rfl⟩)

/-- A random feasible set with joint coverage gives the same coverage for
any score error computed on the very same candidate and observed dataset. -/
theorem coverage {Ω θ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (truth : θ)
    (C : Ω→Set θ) (G : Ω→θ→ℝ) (B : Ω→Set ℝ)
    (h : ∀d,(G d) '' (C d) ⊆ B d) :
    μ {d | truth∈C d} ≤ μ {d | G d truth∈B d} :=
  measure_mono (fun d hd => h d ⟨truth,hd,rfl⟩)

/-- Image values for at most k hidden labels need only exhaust the feasible
union. No common compact domain or attainment of an optimum is needed. -/
theorem cap_limits (a : ℕ→Set ℝ) (hm : Monotone a) (hne : (a 0).Nonempty)
    (hl : BddBelow (⋃ n,a n)) (hu : BddAbove (⋃ n,a n)) :
    Antitone (fun n => sInf (a n)) ∧ Monotone (fun n => sSup (a n)) ∧
    Tendsto (fun n => sInf (a n)) atTop (nhds (sInf (⋃n,a n))) ∧
    Tendsto (fun n => sSup (a n)) atTop (nhds (sSup (⋃n,a n))) := by
  have ne (n : ℕ) := hne.mono (hm (Nat.zero_le n))
  have sub (n : ℕ) : a n ⊆ ⋃m,a m := subset_iUnion a n
  have allne := hne.mono (sub 0)
  have anti : Antitone (fun n => sInf (a n)) :=
    fun i j hij => csInf_le_csInf (hl.mono (sub j)) (ne i) (hm hij)
  have mono : Monotone (fun n => sSup (a n)) :=
    fun i j hij => csSup_le_csSup (hu.mono (sub j)) (ne i) (hm hij)
  refine ⟨anti,mono,tendsto_atTop_isGLB anti ⟨?_,?_⟩,tendsto_atTop_isLUB mono ⟨?_,?_⟩⟩
  · rintro _ ⟨n,rfl⟩;exact csInf_le_csInf hl (ne n) (sub n)
  · intro b hb
    apply le_csInf allne
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (hb (mem_range_self n)).trans (csInf_le (hl.mono (sub n)) hn)
  · rintro _ ⟨n,rfl⟩;exact csSup_le_csSup hu (ne n) (sub n)
  · intro b hb
    apply csSup_le allne
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (le_csSup (hu.mono (sub n)) hn).trans (hb (mem_range_self n))

/-- A one-sided approximation in each direction yields certified truncation
errors, even if the two approximating hidden trees differ. -/
theorem cap_certificate (small full : Set ℝ) (hi : small⊆full) (hn : small.Nonempty)
    (hl : BddBelow full) (hu : BddAbove full) (d : ℝ)
    (approx : ∀x∈full,(∃y∈small,y≤x+d) ∧ ∃z∈small,x-d≤z) :
    sInf small-d≤sInf full ∧ sInf full≤sInf small ∧
    sSup small≤sSup full ∧ sSup full≤sSup small+d := by
  refine ⟨le_csInf (hn.mono hi) ?_,csInf_le_csInf hl hn hi,csSup_le_csSup hu hn hi,csSup_le (hn.mono hi) ?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := (approx x hx).1
    linarith [csInf_le (hl.mono hi) hy]
  · intro x hx
    obtain ⟨z,hz,he⟩ := (approx x hx).2
    linarith [le_csSup (hu.mono hi) hz]

/-- All three observables, including their dependence through the same
actual pair of trees, retain joint coverage under data-dependent reporting. -/
theorem target_coverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (truth : Candidate)
    (C : Ω→Set Candidate) (reported : Ω→ℝ) :
    μ {d | truth∈C d} ≤ μ {d | truth.targets (reported d)∈
      (fun c : Candidate => c.targets (reported d)) '' (C d)} :=
  measure_mono (fun _ hd => ⟨truth,hd,rfl⟩)

open Finset
def smooth {α} (s : Finset α) (q : α→ℝ) (ρ : ℝ) (i : α) :=
  (1-ρ)*q i+ρ/s.card

/-- The smoothed support may contain zero-mass old labels. The denominator
bound is for the actual metric reference kernel on this support. -/
theorem smoothing {α} (s : Finset α) (q : α→ℝ) (m : MetricSpace α) (ρ : ℝ)
    (V : ℕ) (hr : 2≤s.card) (hv : s.card≤V) (hq : ∀i∈s,0≤q i)
    (hn : ∑i∈s,q i=1) (hp : 0≤ρ) (hp1 : ρ≤1) :
    let q' := smooth s q ρ
    (∑i∈s,q' i=1) ∧
    (∀i∈s,ρ/V≤q' i ∧ q' i≤1-ρ/2) ∧
    (1-(1-ρ/2)^2)/3≤tripleMean s q' (kernelAt m)/2 ∧
    (∑i∈s,|q' i-q i|)≤2*ρ := by
  let w := smooth s q ρ
  have nr : (2:ℝ)≤s.card := by exact_mod_cast hr
  have nv : (s.card:ℝ)≤V := by exact_mod_cast hv
  have pos : (0:ℝ)<s.card := by linarith
  have st : 0≤1-ρ := by linarith
  have const : (∑_i∈s,ρ/(s.card:ℝ))=ρ := by simp only [sum_const,nsmul_eq_mul];field_simp
  have total : ∑i∈s,w i=1 := by simp only [w,smooth,sum_add_distrib,←mul_sum,const,hn];ring
  have p (i) (hi : i∈s) : 0≤w i := add_nonneg (mul_nonneg st (hq i hi)) (div_nonneg hp pos.le)
  have q1 (i) (hi : i∈s) : q i≤1 := hn ▸ single_le_sum hq hi
  have bounds (i) (hi : i∈s) : ρ/V≤w i ∧ w i≤1-ρ/2 := by
    have a : ρ/V≤ρ/(s.card:ℝ) := div_le_div_of_nonneg_left hp pos nv
    have b : ρ/(s.card:ℝ)≤ρ/2 := div_le_div_of_nonneg_left hp (by norm_num) nr
    change _ ≤ (1-ρ)*q i+ρ/s.card ∧ (1-ρ)*q i+ρ/s.card≤_
    constructor
    · linarith [mul_nonneg st (hq i hi)]
    · nlinarith [mul_le_mul_of_nonneg_left (q1 i hi) st]
  have cubes : (∑i∈s,(w i)^3)≤(1-ρ/2)^2 := by
    calc
      _ ≤ ∑i∈s, w i*(1-ρ/2)^2 := by
        apply sum_le_sum;intro i hi
        rw [pow_succ',pow_two (w i),←pow_two (w i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p i hi) (bounds i hi).2 _) (p i hi)
      _ = _ := by rw [←sum_mul,total,one_mul]
  refine ⟨total,bounds,?_,?_⟩
  · rw [HiddenAtom.finite_denominator _ _ _ total];linarith
  · calc
      _ ≤ ∑i∈s,(ρ/s.card+ρ*q i) := by
        apply sum_le_sum;intro i hi
        change |(1-ρ)*q i+ρ/s.card-q i|≤_
        rw [show (1-ρ)*q i+ρ/s.card-q i=ρ/s.card-ρ*q i by ring]
        exact abs_le.mpr ⟨by linarith [div_nonneg hp pos.le],by linarith [mul_nonneg hp (hq i hi)]⟩
      _ = _ := by rw [sum_add_distrib,const,←mul_sum,hn];ring

end
end TreeInference.JointProjection
