import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Finite-sample ranks, pruning, and the reference-point denominator from
E04 and E07. Sums over sample outcomes count ties with multiplicity. -/
namespace TreeInference
open scoped BigOperators
noncomputable section

/-- Count an inclusive upper tail on a finite conditional sample space. -/
def upperCount {ι : Type*} (s : Finset ι) (score : ι → ℝ) (x : ι) : ℕ :=
  (s.filter (fun y => score x ≤ score y)).card

/-- A uniform draw from this finite population rejects with probability
at most k / |s| under the inclusive upper-rank rule, even with ties. -/
theorem inclusiveRank_valid {ι : Type*} (s : Finset ι) (score : ι → ℝ) (k : ℕ) :
    (s.filter (fun x => upperCount s score x ≤ k)).card ≤ k := by
  classical
  let accepted := s.filter (fun x => upperCount s score x ≤ k)
  change accepted.card ≤ k
  by_cases h : accepted.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image accepted score h
    have ha' : upperCount s score a ≤ k := (Finset.mem_filter.mp ha).2
    refine le_trans (Finset.card_le_card (t := s.filter (fun x => score a ≤ score x)) ?_) ha'
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hmin x hx⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Common envelopes enclose each tree's permutation tail count. -/
theorem upperCount_envelopes {ι : Type*} (s : Finset ι) (l f u : ι → ℝ) (x : ι)
    (hl : ∀ i, l i ≤ f i) (hu : ∀ i, f i ≤ u i) :
    (s.filter (fun y => u x ≤ l y)).card ≤ upperCount s f x ∧
      upperCount s f x ≤ (s.filter (fun y => l x ≤ u y)).card := by
  constructor <;> apply Finset.card_le_card <;> intro y hy
  · obtain ⟨hy, hc⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, (hu x).trans (hc.trans (hl y))⟩
  · obtain ⟨hy, hc⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, (hl x).trans (hc.trans (hu y))⟩

/-- The depth residual is its centered abundance-depth product.
The reference weights can be uniform or any normalized distribution. -/
theorem depth_decomposition {ι : Type*} [Fintype ι] (p u d : ι → ℝ)
    (hp : ∑ i, p i = 1) (hu : ∑ i, u i = 1) (entropy logLeaves : ℝ) :
    (∑ i, p i * d i) - entropy =
      ((∑ i, u i * d i) - logLeaves) + (logLeaves - entropy) +
      ∑ i, (p i - u i) * (d i - ∑ j, u j * d j) := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hu]
  ring

/-- E07's algebraic pruning correction for the retained descendant mass
and entropy numerator. The tree-specific increments are G and U. -/
theorem pruning_correction (A B G U : ℝ) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hU : 0 ≤ U) (hBU : U < B) :
    (A + G) / (B - U) - A / B = (G + A / B * U) / (B - U) ∧
      0 ≤ (A + G) / (B - U) - A / B := by
  have hB := hU.trans_lt hBU
  have hD := sub_pos.mpr hBU
  have h : (A + G) / (B - U) - A / B = (G + A / B * U) / (B - U) := by
    field_simp [hB.ne', hD.ne']
    ring
  exact ⟨h, h ▸ div_nonneg (add_nonneg hG (mul_nonneg (div_nonneg hA hB.le) hU)) hD.le⟩

/-- On the event of identical observable data, absolute risk obeys the
two-point lower bound. The sums integrate over a shared finite coupling. -/
theorem indistinguishable_event_risk {ι : Type*} [Fintype ι] (E : Finset ι)
    (w t₁ t₂ : ι → ℝ) (a b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hE : ∀ i ∈ E, t₁ i = t₂ i) :
    (∑ i ∈ E, w i) * |a - b| / 2 ≤
      max (∑ i, w i * |a - t₁ i|) (∑ i, w i * |t₂ i - b|) := by
  classical
  let r₁ := ∑ i, w i * |a - t₁ i|
  let r₂ := ∑ i, w i * |t₂ i - b|
  have h : (∑ i ∈ E, w i) * |a - b| ≤ r₁ + r₂ := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ E, (w i * |a - t₁ i| + w i * |t₂ i - b|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_add, hE i hi]
        exact mul_le_mul_of_nonneg_left (abs_sub_le a (t₂ i) b) (hw i)
      _ ≤ ∑ i, (w i * |a - t₁ i| + w i * |t₂ i - b|) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro i _ _
        exact add_nonneg (mul_nonneg (hw _) (abs_nonneg _)) (mul_nonneg (hw _) (abs_nonneg _))
      _ = _ := Finset.sum_add_distrib
  change _ ≤ max r₁ r₂
  linarith [le_max_left r₁ r₂, le_max_right r₁ r₂]

/-- Two equal common branches and a split of length L in E07-1.
The local limits are 1 and 0, with respective masses 1 and L/2. -/
theorem binary_overlap_jump (L : ℝ) (hL : 0 < L) :
    1 - (1 + L/2 * 0) / (1 + L/2) = L / (2 + L) := by
  field_simp

/-- Binary Shannon entropy in nats, extended to the endpoints by continuity. -/
def binaryEntropy (t : ℝ) : ℝ := Real.negMulLog t + Real.negMulLog (1 - t)

@[fun_prop] theorem binaryEntropy_continuous : Continuous binaryEntropy :=
  Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- E07-1, three-edge star with two common unit edges and rare edge of
length L. This is the limit of the difference between its two-leaf score
and the section formula for the three-leaf star. -/
theorem star_deletion_limit (L : ℝ) :
    Filter.Tendsto (fun t : ℝ =>
      min 1 L / (1 - t + L*t) *
        (1 - (binaryEntropy t + (1-t) * Real.log 2) / Real.log 3))
      (nhds 0) (nhds (min 1 L * (1 - Real.log 2 / Real.log 3))) := by
  let f := fun t : ℝ => min 1 L / (1 - t + L*t) *
        (1 - (binaryEntropy t + (1-t) * Real.log 2) / Real.log 3)
  have hc : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := norm_num)
  simpa [f] using hc.tendsto

theorem binaryEntropy_half : binaryEntropy (1/2) = Real.log 2 := by
  rw [binaryEntropy, show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  simp [Real.negMulLog, Real.log_div]
  ring

/-- E07-1, binary three-leaf example, including the entropy limits.
The section score before deletion converges to 1/(1+L/2). -/
theorem binary_deletion_limit (L : ℝ) (hL : 0 < L) :
    Filter.Tendsto (fun t : ℝ =>
      (binaryEntropy ((1-t)/2) / Real.log 2 +
        (L*(1+t)/2) * (binaryEntropy (2*t/(1+t)) / Real.log 2)) /
        (1 + L*(1+t)/2))
      (nhds 0) (nhds (1 / (1 + L/2))) := by
  let f := fun t : ℝ => (binaryEntropy ((1-t)/2) / Real.log 2 +
        (L*(1+t)/2) * (binaryEntropy (2*t/(1+t)) / Real.log 2)) /
        (1 + L*(1+t)/2)
  have hc : ContinuousAt f 0 := by
    dsimp [f]
    have hb : ContinuousAt (fun t : ℝ => binaryEntropy ((1-t)/2)) 0 :=
      binaryEntropy_continuous.continuousAt.comp (by fun_prop)
    have hb' : ContinuousAt (fun t : ℝ => binaryEntropy (2*t/(1+t))) 0 :=
      binaryEntropy_continuous.continuousAt.comp (by fun_prop (disch := norm_num))
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · dsimp
      linarith
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hh : binaryEntropy (2⁻¹ : ℝ) = Real.log 2 := by simpa using binaryEntropy_half
  simpa [f, hh, hlog] using hc.tendsto

/-- E04-1's direction interval for a weighted reference population. -/
theorem robust_effect_interval {ι : Type*} [Fintype ι] (w l f u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, l i ≤ f i) (hu : ∀ i, f i ≤ u i) (x : ι) :
    l x - ∑ i, w i * u i ≤ f x - ∑ i, w i * f i ∧
    f x - ∑ i, w i * f i ≤ u x - ∑ i, w i * l i := by
  constructor
  · exact sub_le_sub (hl x) (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw i)))
  · exact sub_le_sub (hu x) (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i)))

/-- Recomputing positive outdegrees on the retained rows increases the
normalized entropy numerator. Each bH is descendant mass times local
entropy and may vanish at a deleted or unary row. -/
theorem pruned_node_sums {ι : Type*} [Fintype ι] (bH : ι → ℝ) (d r : ι → ℕ)
    (hnonneg : ∀ i, 0 ≤ bH i) (hdegree : ∀ i, bH i ≠ 0 → 2 ≤ r i ∧ r i ≤ d i) :
    (∑ i, bH i / Real.log (r i)) - (∑ i, bH i / Real.log (d i)) =
      ∑ i, bH i * (1 / Real.log (r i) - 1 / Real.log (d i)) ∧
    (∑ i, bH i / Real.log (d i)) ≤ ∑ i, bH i / Real.log (r i) := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : bH i = 0
    · simp [h]
    obtain ⟨hr, hd⟩ := hdegree i h
    have hr' : 1 < (r i : ℝ) := by exact_mod_cast (show 1 < r i by omega)
    have hd' : (r i : ℝ) ≤ d i := by exact_mod_cast hd
    exact div_le_div_of_nonneg_left (hnonneg i) (Real.log_pos hr')
      (Real.log_le_log (by linarith) hd')

/-- Steinhaus distance between x and y relative to z. Lean's real division
assigns zero to the diagonal 0/0. -/
def referenceDistance {ι : Type*} [MetricSpace ι] (x y z : ι) : ℝ :=
  2 * dist x y / (dist x y + dist y z + dist z x)

/-- The sum of the three reference distances is 2 off the full diagonal. -/
theorem referenceDistance_cycle {ι : Type*} [MetricSpace ι] [DecidableEq ι] (x y z : ι) :
    referenceDistance x y z + referenceDistance y z x + referenceDistance z x y =
      if x = y ∧ y = z then 0 else 2 := by
  classical
  by_cases he : x = y ∧ y = z
  · obtain ⟨rfl, rfl⟩ := he
    simp [referenceDistance]
  · rw [if_neg he]
    have h : 0 < dist x y + dist y z + dist z x := by
      by_contra! h
      have hxy : 0 ≤ dist x y := dist_nonneg
      have hyz : 0 ≤ dist y z := dist_nonneg
      have hzx : 0 ≤ dist z x := dist_nonneg
      have ha : dist x y = 0 := by linarith
      have hb : dist y z = 0 := by linarith
      exact he ⟨dist_eq_zero.mp ha, dist_eq_zero.mp hb⟩
    unfold referenceDistance
    rw [show dist y z + dist z x + dist x y = dist x y + dist y z + dist z x by ring,
        show dist z x + dist x y + dist y z = dist x y + dist y z + dist z x by ring]
    field_simp [h.ne']
    ring

private def tripleSum {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, f x y z

private theorem tripleSum_rotate {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    tripleSum (fun x y z => f y z x) = tripleSum f := by
  unfold tripleSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem tripleSum_add {ι : Type*} [Fintype ι] (f g : ι → ι → ι → ℝ) :
    tripleSum (fun x y z => f x y z + g x y z) = tripleSum f + tripleSum g := by
  simp [tripleSum, Finset.sum_add_distrib]

/-- W⋆ uses half of the ordered pair sum (the diagonal contributes zero).
The closed form applies to any finite metric space. -/
theorem reference_denominator {ι : Type*} [Fintype ι] [MetricSpace ι] (p : ι → ℝ)
    (hp : ∑ x, p x = 1) :
    (∑ x, ∑ y, ∑ z, p x * p y * p z * referenceDistance x y z) / 2 =
      (1 - ∑ x, p x ^ 3) / 3 := by
  classical
  let f := fun x y z => p x * p y * p z * referenceDistance x y z
  let rot := fun x y z => f y z x
  have hcycle (x y z : ι) :
      f x y z + rot x y z + rot y z x =
      2 * (p x * p y * p z) - (if x = y ∧ y = z then 2 * p x ^ 3 else 0) := by
    calc
      _ = p x * p y * p z * (referenceDistance x y z + referenceDistance y z x +
              referenceDistance z x y) := by dsimp [rot, f]; ring
      _ = _ := by
        rw [referenceDistance_cycle]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          ring
        · ring
  have hsum : tripleSum (fun x y z => f x y z + rot x y z + rot y z x) =
      2 - 2 * ∑ x, p x ^ 3 := by
    simp only [tripleSum, hcycle, Finset.sum_sub_distrib]
    simp_rw [show ∀ x y z, 2 * (p x * p y * p z) = ((2 * p x) * p y) * p z
      by intros; ring, ← Finset.mul_sum, hp, mul_one]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, sub_left_inj]
    simp [← Finset.mul_sum, hp, ← Finset.sum_mul]
  rw [tripleSum_add, tripleSum_add, tripleSum_rotate rot, show tripleSum rot = tripleSum f
      from tripleSum_rotate f] at hsum
  change tripleSum f / 2 = _
  linarith

/-- E07-2. A pair in different child branches compares their total masses. -/
def splitBalance (a b : ℝ) : ℝ := 4*a*b / (a+b)^2

theorem splitBalance_unit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ splitBalance a b ∧ splitBalance a b ≤ 1 := by
  by_cases hz : a + b = 0
  · simp [splitBalance, hz]
  · constructor
    · unfold splitBalance
      positivity
    · apply (div_le_one (sq_pos_of_ne_zero hz)).mpr
      nlinarith [sq_nonneg (a-b)]

/-- Numerator summands indexed by their two endpoints and the two
child subtrees of their least common ancestor. -/
def splitTerm {ι : Type*} (p : ι → ℝ) (x y : ι) (A B : Finset ι) (d : ℝ) : ℝ :=
  p x * p y * d * splitBalance (∑ i ∈ A, p i) (∑ i ∈ B, p i)

/-- A disappearing endpoint kills the *whole weighted term*, including
at the zero denominator of the local split score. -/
theorem splitTerm_tendsto {ι τ : Type*} {l : Filter τ} (x y : ι) (A B : Finset ι)
    (hx : x ∈ A) (d : ℝ) (hd : 0 ≤ d)
    (p : τ → ι → ℝ) (q : ι → ℝ) (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ i, Filter.Tendsto (fun t => p t i) l (nhds (q i))) :
    Filter.Tendsto (fun t => splitTerm (p t) x y A B d) l (nhds (splitTerm q x y A B d)) := by
  let a := ∑ i ∈ A, q i
  let b := ∑ i ∈ B, q i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hq i)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => hq i)
  have hw := ((hc x).mul (hc y)).mul_const d
  by_cases hz : a + b = 0
  · have hqx : q x ≤ a := Finset.single_le_sum (fun i _ => hq i) hx
    have hzero : q x = 0 := by linarith [hq x]
    simp only [splitTerm, hzero, zero_mul] at hw ⊢
    apply squeeze_zero _ _ hw
    · intro t
      apply mul_nonneg (mul_nonneg (mul_nonneg (hp t x) (hp t y)) hd)
      exact (splitBalance_unit (Finset.sum_nonneg (fun i _ => hp t i))
        (Finset.sum_nonneg (fun i _ => hp t i))).1
    · intro t
      apply mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hp t x) (hp t y)) hd)
      exact (splitBalance_unit (Finset.sum_nonneg (fun i _ => hp t i))
        (Finset.sum_nonneg (fun i _ => hp t i))).2
  · have hA := tendsto_finset_sum A (fun i _ => hc i)
    have hB := tendsto_finset_sum B (fun i _ => hc i)
    exact hw.mul (((hA.const_mul 4).mul hB).div ((hA.add hB).pow 2) (pow_ne_zero _ hz))

/-- The pair representation of a fixed metric tree records all comparison
pairs in P and incomparable pairs in S. For each pair in S, A and B
list the vertices in the two respective child subtrees. -/
def pairScore {ι : Type*} (P S : Finset (ι × ι)) (A B : ι × ι → Finset ι)
    (d : ι × ι → ℝ) (p : ι → ℝ) : ℝ :=
  (∑ e ∈ S, splitTerm p e.1 e.2 (A e) (B e) (d e)) /
    (∑ e ∈ P, p e.1 * p e.2 * d e)

/-- Continuity of B on a fixed branch system whenever the limiting
expected distance is positive. Both surviving and vanishing pairs are allowed. -/
theorem pairScore_tendsto {ι τ : Type*} {l : Filter τ} (P S : Finset (ι × ι))
    (A B : ι × ι → Finset ι) (d : ι × ι → ℝ) (p : τ → ι → ℝ) (q : ι → ℝ)
    (hS : ∀ e ∈ S, e.1 ∈ A e ∧ e.2 ∈ B e ∧ 0 ≤ d e)
    (hp : ∀ t i, 0 ≤ p t i) (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ i, Filter.Tendsto (fun t => p t i) l (nhds (q i)))
    (hw : 0 < ∑ e ∈ P, q e.1 * q e.2 * d e) :
    Filter.Tendsto (fun t => pairScore P S A B d (p t)) l (nhds (pairScore P S A B d q)) := by
  unfold pairScore
  apply Filter.Tendsto.div _ _ hw.ne'
  · apply tendsto_finset_sum
    intro e he
    obtain ⟨hx, _, hd⟩ := hS e he
    exact splitTerm_tendsto e.1 e.2 (A e) (B e) hx (d e) hd p q hp hq hc
  · exact tendsto_finset_sum P (fun e _ => ((hc e.1).mul (hc e.2)).mul_const (d e))


/-- A metric bounds the total weight of pairs avoiding a dominant atom by
the mass of the remainder times its first distance moment from the atom. -/
theorem residual_pair_distance {ι : Type*} [PseudoMetricSpace ι] (s : Finset ι)
    (x : ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * dist i j) / 2 ≤
      (∑ i ∈ s, p i) * (∑ j ∈ s, p j * dist j x) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, p i * p j * dist i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (p i * dist i x * p j + p i * (p j * dist j x)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ p i * p j * (dist i x + dist x j) :=
        mul_le_mul_of_nonneg_left (dist_triangle i x j) (mul_nonneg (hp i) (hp j))
      _ = _ := by rw [dist_comm x j]; ring
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith [mul_comm (∑ i ∈ s, p i) (∑ j ∈ s, p j * dist j x)]

/-- The quantitative single-atom bound once the pair numerator is split
into pairs touching the atom and pairs avoiding it. -/
theorem one_atom_bound {eps common rare numerator : ℝ} (he : 0 ≤ eps)
    (hc : 0 ≤ common) (hr : 0 ≤ rare) (hm : (1-eps)*rare ≤ eps*common)
    (hn : numerator ≤ 4*eps*common + rare) :
    numerator / (common + rare) ≤ 5*eps := by
  by_cases hz : common + rare = 0
  · simp [hz, he]
  apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg hc hr) (Ne.symm hz))).mpr
  nlinarith [mul_nonneg he hr]

/-- An attached subtree moves its mass to its parent. The lost denominator
is its internal descendant mass Bsub plus its total mass t. -/
theorem merge_score_difference (A B ASub BSub t loss gain : ℝ)
    (hB : B ≠ 0) (hnew : B - t - BSub ≠ 0) :
    (A - ASub - loss + gain) / (B - t - BSub) - A/B =
      (A/B * (t + BSub) - ASub - loss + gain) / (B - t - BSub) := by
  field_simp [hB, hnew]
  ring


/-! E07 uses one row per child of each branching vertex. child e is the
set of possible terminals below that child, parent e the set below all
children of its parent, and base e the logarithm of the parent's degree. -/
section ConditionalEntropy
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def branchMass (s : Finset V) (p : V → ℝ) := ∑ i ∈ s, p i

def branchShare (child parent : E → Finset V) (p : V → ℝ) (e : E) :=
  branchMass (child e) p / branchMass (parent e) p

def branchCost (child parent : E → Finset V) (base : E → ℝ) (p : V → ℝ) (e : E) :=
  -Real.log (branchShare child parent p e) / base e

def pathCost (child parent : E → Finset V) (base : E → ℝ) (p : V → ℝ) (i : V) :=
  ∑ e, if i ∈ child e then branchCost child parent base p e else 0

def entropyNumerator (child parent : E → Finset V) (base : E → ℝ) (p : V → ℝ) :=
  ∑ e, branchMass (child e) p * branchCost child parent base p e

def conditionalKL (child parent : E → Finset V) (base : E → ℝ) (q p : V → ℝ) :=
  ∑ e, branchMass (child e) q *
    (Real.log (branchShare child parent q e / branchShare child parent p e) / base e)

private theorem exchange_path_sum (child : E → Finset V) (cost : E → ℝ) (q : V → ℝ) :
    (∑ e, branchMass (child e) q * cost e) =
      ∑ i, (∑ e, if i ∈ child e then cost e else 0) * q i := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [branchMass, Finset.sum_mul, ite_mul, ← Finset.sum_filter, mul_comm, Finset.mul_sum]

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem branchShare_pos (child parent : E → Finset V) (p : V → ℝ) (e : E)
    (hc : child e ⊆ parent e) (hp : ∀ i, 0 ≤ p i) (hm : 0 < branchMass (child e) p) :
    0 < branchShare child parent p e := by
  apply div_pos hm
  exact lt_of_lt_of_le hm (Finset.sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => hp i))

/-- Cross-entropy identity including zero comparison masses and mixed
logarithm bases. The incidence sets can encode internal terminals. -/
theorem cross_entropy_by_paths (child parent : E → Finset V) (base : E → ℝ) (p q : V → ℝ)
    (hc : ∀ e, child e ⊆ parent e) (hm : ∀ e, 0 < branchMass (child e) p)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    entropyNumerator child parent base q =
      (∑ i, pathCost child parent base p i * q i) - conditionalKL child parent base q p := by
  unfold pathCost
  rw [← exchange_path_sum]
  unfold entropyNumerator conditionalKL
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hz : branchMass (child e) q = 0
  · simp [hz]
  · have hm' : 0 < branchMass (child e) q :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hq i)) (Ne.symm hz)
    have h0 := branchShare_pos child parent p e (hc e) hp (hm e)
    have h1 := branchShare_pos child parent q e (hc e) hq hm'
    rw [Real.log_div h1.ne' h0.ne']
    unfold branchCost
    ring

/-- E07 equation (3), after encoding the original tree as its branch rows
and terminal depths. This derives the remainder from relative entropies. -/
theorem score_change_conditionalKL (child parent : E → Finset V) (base : E → ℝ)
    (p q depth : V → ℝ) (hc : ∀ e, child e ⊆ parent e)
    (hm : ∀ e, 0 < branchMass (child e) p) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hDp : (∑ i, depth i * p i) ≠ 0) (hDq : (∑ i, depth i * q i) ≠ 0) :
    let Dp := ∑ i, depth i * p i
    let Dq := ∑ i, depth i * q i
    let Jp := entropyNumerator child parent base p / Dp
    let Jq := entropyNumerator child parent base q / Dq
    let g := fun i => (pathCost child parent base p i - Jp * depth i) / Dp
    Dq * (Jq - Jp) = Dp * (∑ i, g i * (q i - p i)) - conditionalKL child parent base q p := by
  dsimp only
  let cp := pathCost child parent base p
  let Ap := entropyNumerator child parent base p
  let Aq := entropyNumerator child parent base q
  let Dp := ∑ i, depth i * p i
  let Dq := ∑ i, depth i * q i
  let K := conditionalKL child parent base q p
  have hAp : (∑ i, cp i * p i) = Ap :=
    (exchange_path_sum child (branchCost child parent base p) p).symm
  have hAq : Aq = (∑ i, cp i * q i) - K := cross_entropy_by_paths child parent base p q hc hm hp hq
  change Dq * (Aq / Dq - Ap / Dp) =
    Dp * (∑ i, (cp i - Ap / Dp * depth i) / Dp * (q i - p i)) - K
  have hscale (i : V) : Dp * ((cp i - Ap / Dp * depth i) / Dp * (q i - p i)) =
      cp i * q i - cp i * p i - Ap/Dp * (depth i * q i) + Ap/Dp * (depth i * p i) := by
    have h : Dp ≠ 0 := hDp
    field_simp [h]
    ring
  rw [Finset.mul_sum]
  simp_rw [hscale, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hAp, ← show Dp = ∑ i, depth i * p i from rfl, ← show Dq = ∑ i, depth i * q i from rfl]
  have hd₁ : Dp ≠ 0 := hDp
  have hd₂ : Dq ≠ 0 := hDq
  rw [hAq]
  field_simp [hd₁, hd₂]
  ring

end ConditionalEntropy


end
end TreeInference
