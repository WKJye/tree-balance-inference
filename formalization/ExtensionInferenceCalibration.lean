import ExtensionInference

/-! E04, exact finite conditional inference. Different observations may
have different probabilities; group elements with equal scores count ties. -/
noncomputable section
namespace TreeInference
open scoped BigOperators

structure FiniteLaw (ι : Type*) where
  support : Finset ι
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i ∈ support, weight i = 1

namespace FiniteLaw
variable {ι : Type*}

def prob (μ : FiniteLaw ι) (P : ι → Prop) : ℝ := by
  classical exact ∑ x ∈ μ.support.filter P, μ.weight x

theorem prob_nonneg (μ : FiniteLaw ι) (P : ι → Prop) : 0 ≤ μ.prob P := by
  classical exact Finset.sum_nonneg (fun x _ => μ.nonneg x)

theorem prob_le_one (μ : FiniteLaw ι) (P : ι → Prop) : μ.prob P ≤ 1 := by
  classical
  rw [← μ.total]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  exact fun i _ _ => μ.nonneg i

theorem prob_mono (μ : FiniteLaw ι) (P Q : ι → Prop)
    (h : ∀ i ∈ μ.support, P i → Q i) : μ.prob P ≤ μ.prob Q := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => μ.nonneg i)
  intro i hi
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,h i hm hc⟩

theorem prob_or_le (μ : FiniteLaw ι) (P Q : ι → Prop) :
    μ.prob (fun i => P i ∨ Q i) ≤ μ.prob P + μ.prob Q := by
  classical
  simp only [prob, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq,μ.nonneg]

/-- Conditionalization on any positive-probability event. -/
def condition (μ : FiniteLaw ι) (H : ι → Prop) (h : 0 < μ.prob H) : FiniteLaw ι := by
  classical
  exact ⟨μ.support.filter H, fun i => μ.weight i / μ.prob H,
    fun i => div_nonneg (μ.nonneg i) h.le, by rw [← Finset.sum_div]; exact div_self h.ne'⟩

theorem condition_prob (μ : FiniteLaw ι) (H P : ι → Prop) (h : 0 < μ.prob H) :
    (μ.condition H h).prob P = μ.prob (fun i => H i ∧ P i) / μ.prob H := by
  classical
  simp only [prob, condition, Finset.filter_filter, Finset.sum_div]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp

/-- Inclusive upper-tail probability for an observation. -/
def upper (μ : FiniteLaw ι) (score : ι → ℝ) (x : ι) :=
  μ.prob (fun y => score x ≤ score y)

def valid (μ : FiniteLaw ι) (p : ι → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 → μ.prob (fun x => p x ≤ α) ≤ α

theorem upper_valid (μ : FiniteLaw ι) (score : ι → ℝ) : μ.valid (μ.upper score) := by
  classical
  intro α hα _
  let r := μ.support.filter (fun x => μ.upper score x ≤ α)
  by_cases hr : r.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image r score hr
    have hpx : μ.upper score x ≤ α := (Finset.mem_filter.mp hx).2
    apply le_trans _ hpx
    apply μ.prob_mono
    intro i hi hpi
    exact hmin i (Finset.mem_filter.mpr ⟨hi,hpi⟩)
  · change (∑ i ∈ r, μ.weight i) ≤ α
    simpa [Finset.not_nonempty_iff_eq_empty.mp hr] using hα

/-- The rejection probability conditional on H, using tail probabilities
computed within H, is at most α. No assumption about ties is needed. -/
theorem conditional_upper_valid (μ : FiniteLaw ι) (H : ι → Prop) (h : 0 < μ.prob H)
    (score : ι → ℝ) (α : ℝ) (hα : 0 ≤ α) (h1 : α ≤ 1) :
    μ.prob (fun i => H i ∧ (μ.condition H h).upper score i ≤ α) / μ.prob H ≤ α := by
  rw [← condition_prob]
  exact (μ.condition H h).upper_valid score α hα h1

def uniform (s : Finset ι) (hs : s.Nonempty) : FiniteLaw ι :=
  ⟨s, fun _ => (s.card : ℝ)⁻¹, fun _ => by positivity,
    by have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
       simp [hcard]⟩

/-- Connect the weighted law to the discrete upperCount used by the
exhaustive permutation implementation. -/
theorem uniform_upper_count (s : Finset ι) (hs : s.Nonempty) (score : ι → ℝ) (x : ι) :
    (uniform s hs).upper score x = upperCount s score x / (s.card : ℝ) := by
  classical
  simp [upper, prob, uniform, upperCount, div_eq_mul_inv]

/-- Finite mixtures of conditionally valid rows are valid unconditionally. -/
theorem mixture_valid {κ : Type*} (μ : FiniteLaw ι) (ν : ι → FiniteLaw κ) (p : ι → κ → ℝ)
    (hv : ∀ i ∈ μ.support, (ν i).valid (p i)) (α : ℝ) (hα : 0 ≤ α) (h1 : α ≤ 1) :
    (∑ i ∈ μ.support, μ.weight i * (ν i).prob (fun j => p i j ≤ α)) ≤ α := by
  calc
    _ ≤ ∑ i ∈ μ.support, μ.weight i * α :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi α hα h1) (μ.nonneg i))
    _ = α := by rw [← Finset.sum_mul, μ.total, one_mul]

/-- Interchange the two finite sampling stages, allowing arbitrary atoms. -/
theorem swap_probability_sum {κ : Type*} (μ : FiniteLaw ι) (ν : FiniteLaw κ) (P : ι → κ → Prop) :
    (∑ i ∈ μ.support, μ.weight i * ν.prob (fun j => P i j)) =
      ∑ j ∈ ν.support, ν.weight j * μ.prob (fun i => P i j) := by
  classical
  simp only [prob, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by rw [mul_comm]))

end FiniteLaw

/-- Inclusive p-value over all transformations of the observed sample. -/
def permutationP (G : Type*) {ι : Type*} [Group G] [Fintype G] [MulAction G ι]
    (score : ι → ℝ) (x : ι) : ℝ :=
  (FiniteLaw.uniform (Finset.univ : Finset G) Finset.univ_nonempty).prob
    (fun g => score x ≤ score (g • x))

private theorem permutation_at_transform {G ι : Type*} [Group G] [Fintype G] [MulAction G ι]
    (score : ι → ℝ) (x : ι) (g : G) :
    permutationP G score (g • x) =
      (FiniteLaw.uniform (Finset.univ : Finset G) Finset.univ_nonempty).upper
        (fun h : G => score (h • x)) g := by
  classical
  simp only [permutationP, FiniteLaw.upper, FiniteLaw.prob, FiniteLaw.uniform, Finset.sum_filter]
  let f := fun h : G => if score (g • x) ≤ score (h • x) then ((Finset.univ : Finset G).card : ℝ)⁻¹ else 0
  simpa only [f, Equiv.coe_mulRight, mul_smul] using Equiv.sum_comp (Equiv.mulRight g) f

/-- Finite group permutation validity under exchangeability of the actual
sampling law, even for nonfree actions, ties, and multiple orbits. -/
theorem permutation_valid {G ι : Type*} [Group G] [Fintype G] [MulAction G ι]
    (μ : FiniteLaw ι) (score : ι → ℝ)
    (hinv : ∀ (g : G) (P : ι → Prop), μ.prob (fun x => P (g • x)) = μ.prob P) :
    μ.valid (permutationP G score) := by
  let ν := FiniteLaw.uniform (Finset.univ : Finset G) Finset.univ_nonempty
  let p := permutationP G score
  intro α hα h1
  let reject := fun x => p x ≤ α
  have hcond (i : ι) : ν.prob (fun g : G => reject (g • i)) ≤ α := by
    change ν.prob (fun g : G => permutationP G score (g • i) ≤ α) ≤ α
    simp_rw [permutation_at_transform]
    exact ν.upper_valid (fun g : G => score (g • i)) α hα h1
  calc
    μ.prob reject = (∑ g ∈ ν.support, ν.weight g * μ.prob reject) := by
      rw [← Finset.sum_mul, ν.total, one_mul]
    _ = ∑ g ∈ ν.support, ν.weight g * μ.prob (fun x => reject (g • x)) := by
      exact Finset.sum_congr rfl (fun g _ => by rw [hinv g reject])
    _ = ∑ x ∈ μ.support, μ.weight x * ν.prob (fun g : G => reject (g • x)) :=
      (μ.swap_probability_sum ν (fun x g => reject (g • x))).symm
    _ ≤ ∑ x ∈ μ.support, μ.weight x * α :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcond x) (μ.nonneg x))
    _ = α := by rw [← Finset.sum_mul, μ.total, one_mul]

/-- The candidate set may depend on the observed sample. -/
def worstP {ι θ : Type*} (C : ι → Finset θ) (hc : ∀ i, (C i).Nonempty)
    (p : θ → ι → ℝ) (x : ι) := (C x).sup' (hc x) (fun t => p t x)

theorem worstP_valid {ι θ : Type*} (μ : FiniteLaw ι) (C : ι → Finset θ)
    (hc : ∀ i, (C i).Nonempty) (p : θ → ι → ℝ) (truth : θ)
    (hcov : ∀ x ∈ μ.support, truth ∈ C x) (hv : μ.valid (p truth)) :
    μ.valid (worstP C hc p) := by
  intro α hα h1
  refine (μ.prob_mono _ _ ?_).trans (hv α hα h1)
  intro i hi hr
  exact (Finset.le_sup' (fun t => p t i) (hcov i hi)).trans hr

/-- Berger–Boos calibration with a random set of reconstructions: the
probability of excluding the true tree is at most γ. The one-tree p-value
must be valid under this same sampling law. -/
theorem missed_coverage_valid {ι θ : Type*} (μ : FiniteLaw ι) (C : ι → Finset θ)
    (hc : ∀ i, (C i).Nonempty) (p : θ → ι → ℝ) (truth : θ) (γ : ℝ)
    (hp : ∀ x ∈ μ.support, ∀ t ∈ C x, 0 ≤ p t x) (hγ : 0 ≤ γ)
    (hmiss : μ.prob (fun x => truth ∉ C x) ≤ γ) (hv : μ.valid (p truth)) :
    μ.valid (fun x => min 1 (worstP C hc p x + γ)) := by
  classical
  intro α hα h1
  by_cases he : α = 1
  · subst α
    exact μ.prob_le_one _
  have hlt : α < 1 := lt_of_le_of_ne h1 he
  by_cases ha : α < γ
  · apply le_trans (μ.prob_mono _ (fun _ => False) ?_)
    · simpa [FiniteLaw.prob] using hα
    intro x hx hrej
    obtain ⟨t,ht⟩ := hc x
    have h0 := (hp x hx t ht).trans (Finset.le_sup' (fun k => p k x) ht)
    have h2 := (min_le_iff.mp hrej).resolve_left (not_le.mpr hlt)
    unfold worstP at h2
    linarith
  · have hz : 0 ≤ α-γ := by linarith
    have hprob := hv (α-γ) hz (by linarith)
    have hsub := μ.prob_mono (fun x => min 1 (worstP C hc p x + γ) ≤ α)
      (fun x => p truth x ≤ α-γ ∨ truth ∉ C x) (by
        intro x _ hrej
        by_cases ht : truth ∈ C x
        · left
          have h2 := (min_le_iff.mp hrej).resolve_left (not_le.mpr hlt)
          have h3 : p truth x ≤ worstP C hc p x := Finset.le_sup' (fun t => p t x) ht
          linarith
        · exact Or.inr ht)
    have hunion := μ.prob_or_le (fun x => p truth x ≤ α-γ) (fun x => truth ∉ C x)
    linarith

/-- Recalibrating the minimum-tail probability of an already valid statistic
on the common orbit never exceeds its observed value. -/
theorem common_orbit_recalibration {ι : Type*} (μ : FiniteLaw ι) (v : ι → ℝ)
    (hv : μ.valid v) (x : ι) (h0 : 0 ≤ v x) (h1 : v x ≤ 1) :
    μ.prob (fun y => v y ≤ v x) ≤ v x := hv (v x) h0 h1

end TreeInference
end
