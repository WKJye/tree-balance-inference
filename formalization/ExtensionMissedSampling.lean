import ExtensionInference
import Mathlib.Algebra.Polynomial.Roots

/-! I.i.d. labelled sampling under deletion of an arbitrary set of nodes;
a fixed-sample obstruction for the three-leaf star. -/
namespace TreeInference.Sampling
open Finset
noncomputable section

def draws {α R : Type*} [CommSemiring R] (s : Finset α) (p : α→R) : ℕ → (List α→R) → R
  | 0, f => f []
  | k+1, f => ∑ i∈s, p i*draws s p k (fun z => f (i::z))

theorem draws_const {α} (s : Finset α) (p : α→ℝ) (k : ℕ) (a : ℝ) :
    draws s p k (fun _ => a) = (∑ i∈s,p i)^k*a := by
  induction k with
  | zero => simp [draws]
  | succ k ih => simp only [draws,ih,←sum_mul,pow_succ'];ring

private theorem draws_nonneg {α} (s : Finset α) (p : α→ℝ) (hp : ∀ i∈s,0≤p i)
    (k : ℕ) (f : List α→ℝ) (hf : ∀ z,0≤f z) : 0≤draws s p k f := by
  induction k generalizing f with
  | zero => exact hf _
  | succ k ih => exact sum_nonneg fun i hi => mul_nonneg (hp i hi) (ih _ (fun _ => hf _))

private theorem draws_mono {α} (s : Finset α) (p : α→ℝ) (hp : ∀ i∈s,0≤p i)
    (k : ℕ) (f g : List α→ℝ) (hf : ∀ z,f z≤g z) : draws s p k f≤draws s p k g := by
  induction k generalizing f g with
  | zero => exact hf _
  | succ k ih =>
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ _ (fun _ => hf _)) (hp i hi)

private theorem draws_sub {α} (s : Finset α) (p : α→ℝ) (k : ℕ) (f g : List α→ℝ) :
    draws s p k (fun z => f z-g z)=draws s p k f-draws s p k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [draws,ih,mul_sub,sum_sub_distrib]

theorem scaled_law {α} (s : Finset α) (p q : α→ℝ) (a : ℝ) (ha : ∀i∈s,p i=a*q i)
    (k : ℕ) (f : List α→ℝ) : draws s p k f=a^k*draws s q k f := by
  induction k generalizing f with
  | zero => simp [draws]
  | succ k ih =>
    simp only [draws,ih,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [ha _ hi,pow_succ]
    ring

theorem survivor_event {α} [DecidableEq α] (s u : Finset α) (p : α→ℝ) (hu : u⊆s)
    (k : ℕ) (f : List α→ℝ) :
    draws s p k (fun z => if ∀ i∈z,i∈u then f z else 0)=draws u p k f := by
  induction k generalizing f with
  | zero => simp [draws]
  | succ k ih =>
    simp only [draws]
    symm
    calc
      _ = ∑ i∈u,p i*draws s p k (fun z => if ∀ j∈i::z,j∈u then f (i::z) else 0) := by
        apply sum_congr rfl
        intro i hi
        simp only [List.forall_mem_cons,hi,true_and,ih]
      _ = _ := by
        apply sum_subset hu
        intro i _ hi
        simp only [List.forall_mem_cons,hi,false_and,↓reduceIte,draws_const,mul_zero]

/-- Error in any bounded pattern statistic calculated on independent labels,
allowing repeated labels. Only tuples containing a deleted node can change. -/
theorem missing_pattern {α} [DecidableEq α] (s u : Finset α) (p q : α→ℝ) (e : ℝ)
    (hu : u⊆s) (hp : ∀i∈s,0≤p i) (hq : ∀i∈u,0≤q i)
    (hp1 : ∑ i∈s,p i=1) (hq1 : ∑ i∈u,q i=1) (he : 0≤e) (he1 : e≤1)
    (hs : ∀i∈u,p i=(1-e)*q i) (k : ℕ) (f g : List α→ℝ)
    (hf : ∀ z,0≤f z ∧ f z≤1) (hg : ∀ z,0≤g z ∧ g z≤1)
    (same : ∀z, (∀i∈z,i∈u) → f z=g z) :
    |draws s p k f-draws u q k g| ≤ 1-(1-e)^k ∧ 1-(1-e)^k≤k*e := by
  let good (z : List α) := ∀i∈z,i∈u
  let kept := fun z => if good z then f z else 0
  let a := (1-e)^k
  have ha : 0≤a := pow_nonneg (sub_nonneg.mpr he1) _
  have ha1 : a≤1 := pow_le_one₀ (sub_nonneg.mpr he1) (by linarith)
  have keepLaw : draws s p k kept = a*draws u q k g := by
    have hfun : kept = fun z => if good z then g z else 0 := by
      funext z
      by_cases h : good z
      · simp [kept,h,same z h]
      · simp [kept,h]
    rw [hfun]
    exact (survivor_event s u p hu k g).trans (scaled_law u p q _ hs k g)
  have goodLaw : draws s p k (fun z => if good z then (1:ℝ) else 0)=a := by
    rw [show draws s p k (fun z => if good z then (1:ℝ) else 0) = draws u p k (fun _=>1) from survivor_event s u p hu k _]
    simp [scaled_law u p q _ hs,draws_const,hq1,a]
  have total : draws s p k (fun _=>1)=1 := by simp [draws_const,hp1]
  have hg0 := draws_nonneg u q hq k g (fun z => (hg z).1)
  have hg1 : draws u q k g≤1 := by
    simpa [draws_const,hq1] using draws_mono u q hq k g (fun _=>1) (fun z => (hg z).2)
  have low : draws s p k kept ≤ draws s p k f := by
    apply draws_mono _ _ hp
    intro z;by_cases h : good z <;> simp [kept,h,(hf z).1]
  have upper : draws s p k f-draws s p k kept≤1-a := by
    rw [←total,←goodLaw,←draws_sub,←draws_sub]
    apply draws_mono _ _ hp
    intro z;by_cases h : good z <;> simp [kept,h,(hf z).2]
  rw [keepLaw] at low upper
  constructor
  · exact abs_le.mpr ⟨by nlinarith only [low,mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hg1)],
      by nlinarith only [upper,mul_nonneg (sub_nonneg.mpr ha1) hg0]⟩
  · have hb := one_add_mul_sub_le_pow (show -(1:ℝ) ≤ 1-e by linarith) k
    linarith

open Polynomial
/-- For polynomial sampling probabilities, any statistic from finitely many
draws has polynomial expectation, without any restriction on the statistic. -/
theorem expectation_polynomial {α} (s : Finset α) (p : α → Polynomial ℝ)
    (k : ℕ) (f : List α → ℝ) (t : ℝ) :
    (draws s p k (fun z => C (f z))).eval t = draws s (fun i => (p i).eval t) k f := by
  induction k generalizing f with
  | zero => simp [draws]
  | succ k ih => simp only [draws,eval_finset_sum,eval_mul,ih]

/-- The right hand side of the star identity cannot be the expectation of a
fixed-size statistic. Evaluation at −1 contradicts the polynomial identity. -/
theorem no_unbiased_star_formula {α} (s : Finset α) (p : α → Polynomial ℝ) (k : ℕ)
    (f : List α → ℝ) :
    ¬ ∀ t ∈ Set.Ioo (0:ℝ) 1, 1-draws s (fun i => (p i).eval t) k f =
      2*t*(5+t)*(1-3*t)^2/(3*(1+t)^4) := by
  intro h
  let P := draws s p k (fun z => C (f z))
  let L : Polynomial ℝ := (1-P)*(C 3*(1+X)^4)
  let R : Polynomial ℝ := C 2*X*(C 5+X)*(1-C 3*X)^2
  have he : L=R := Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono (by
    intro t ht
    have ht0 : 0<t := ht.1
    change L.eval t=R.eval t
    simp only [L,R,eval_mul,eval_sub,eval_add,eval_pow,eval_one,eval_X,eval_C]
    change (1-P.eval t)*(3*(1+t)^4)=_
    dsimp [P]
    rw [expectation_polynomial]
    exact (eq_div_iff (by positivity : (3:ℝ)*(1+t)^4≠0)).mp (h t ht)))
  have hbad := congrArg (Polynomial.eval (-1:ℝ)) he
  norm_num [L,R] at hbad

end
end TreeInference.Sampling
