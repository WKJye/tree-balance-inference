import ExtensionInference

/-! E07-2. The finite sets of nodes may vary, with neither a cardinality
bound nor a bound on distances to disappearing nodes. -/
noncomputable section
namespace TreeInference
open scoped BigOperators
open Filter

private def cube {ι : Type*} (s : Finset ι) := s ×ˢ (s ×ˢ s)

private def tripleWeight {ι : Type*} (p : ι → ℝ) (u : ι × ι × ι) :=
  p u.1 * p u.2.1 * p u.2.2

def tripleMean {ι : Type*} (s : Finset ι) (p : ι → ℝ) (f : ι → ι → ι → ℝ) :=
  ∑ u ∈ cube s, tripleWeight p u * f u.1 u.2.1 u.2.2

private theorem cube_mass {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    (∑ u ∈ cube s, tripleWeight p u) = (∑ i ∈ s, p i)^3 := by
  simp only [cube, Finset.sum_product, tripleWeight, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Discarding triples with any non-surviving coordinate costs at most
1 minus the cube of the surviving mass, uniformly over bounded kernels. -/
theorem disappearing_triple_bound {ι : Type*} (s u : Finset ι) (p : ι → ℝ)
    (f : ι → ι → ι → ℝ) (hu : u ⊆ s) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i ∈ s, p i = 1) (hf : ∀ i j k, 0 ≤ f i j k ∧ f i j k ≤ 1) :
    0 ≤ tripleMean s p f - tripleMean u p f ∧
    tripleMean s p f - tripleMean u p f ≤ 1 - (∑ i ∈ u, p i)^3 := by
  classical
  have hh : cube u ⊆ cube s := Finset.product_subset_product hu (Finset.product_subset_product hu hu)
  unfold tripleMean
  rw [← Finset.sum_sdiff_eq_sub hh]
  have hw (a : ι × ι × ι) : 0 ≤ tripleWeight p a := mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (hf _ _ _).1)
  · calc
      _ ≤ ∑ a ∈ cube s \ cube u, tripleWeight p a :=
        Finset.sum_le_sum (fun a _ => mul_le_of_le_one_right (hw a) (hf _ _ _).2)
      _ = _ := by rw [Finset.sum_sdiff_eq_sub hh, cube_mass, cube_mass, h1]; norm_num

private theorem tripleMean_limit {ι τ : Type*} {l : Filter τ} (s : τ → Finset ι)
    (u : Finset ι) (p : τ → ι → ℝ) (q : ι → ℝ) (f : τ → ι → ι → ι → ℝ) (g : ι → ι → ι → ℝ)
    (hu : ∀ t, u ⊆ s t) (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i ∈ s t, p t i = 1)
    (hqn : ∑ i ∈ u, q i = 1) (hc : ∀ i ∈ u, Tendsto (fun t => p t i) l (nhds (q i)))
    (hb : ∀ t i j k, 0 ≤ f t i j k ∧ f t i j k ≤ 1)
    (hf : ∀ i ∈ u, ∀ j ∈ u, ∀ k ∈ u, Tendsto (fun t => f t i j k) l (nhds (g i j k))) :
    Tendsto (fun t => tripleMean (s t) (p t) (f t)) l (nhds (tripleMean u q g)) := by
  have hmass := tendsto_finset_sum u hc
  rw [hqn] at hmass
  have hz : Tendsto (fun t => 1 - (∑ i ∈ u, p t i)^3) l (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hmass.pow 3)
  have hbnd (t : τ) := disappearing_triple_bound (s t) u (p t) (f t) (hu t) (hp t) (hn t) (hb t)
  have hdiff := squeeze_zero (fun t => (hbnd t).1) (fun t => (hbnd t).2) hz
  have hkeep : Tendsto (fun t => tripleMean u (p t) (f t)) l (nhds (tripleMean u q g)) := by
    unfold tripleMean
    apply tendsto_finset_sum
    intro v hv
    obtain ⟨hi, hjk⟩ := Finset.mem_product.mp hv
    obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
    exact ((((hc _ hi).mul (hc _ hj)).mul (hc _ hk)).mul (hf _ hi _ hj _ hk))
  simpa using hdiff.add hkeep

/-- An explicit metric, allowing a different tree metric at each step. -/
def treeDistance {ι : Type*} (m : MetricSpace ι) (i j : ι) : ℝ :=
  letI := m
  dist i j

def kernelAt {ι : Type*} (m : MetricSpace ι) (i j k : ι) : ℝ :=
  letI := m
  referenceDistance i j k

private theorem kernel_unit {ι : Type*} (m : MetricSpace ι) (i j k : ι) :
    0 ≤ kernelAt m i j k ∧ kernelAt m i j k ≤ 1 := by
  letI := m
  change 0 ≤ 2 * dist i j / _ ∧ 2 * dist i j / _ ≤ 1
  have ha : 0 ≤ dist i j := dist_nonneg
  have hb : 0 ≤ dist j k := dist_nonneg
  have hc : 0 ≤ dist k i := dist_nonneg
  have ht : dist i j ≤ dist j k + dist k i := by
    simpa [dist_comm i j] using dist_triangle j k i
  constructor
  · positivity
  · by_cases hz : dist i j + dist j k + dist k i = 0
    · simp [hz]
    · apply (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mpr
      linarith

private theorem kernel_limit {ι τ : Type*} {l : Filter τ} (m : τ → MetricSpace ι) (m₀ : MetricSpace ι)
    (i j k : ι) (hij : Tendsto (fun t => treeDistance (m t) i j) l (nhds (treeDistance m₀ i j)))
    (hjk : Tendsto (fun t => treeDistance (m t) j k) l (nhds (treeDistance m₀ j k)))
    (hki : Tendsto (fun t => treeDistance (m t) k i) l (nhds (treeDistance m₀ k i))) :
    Tendsto (fun t => kernelAt (m t) i j k) l (nhds (kernelAt m₀ i j k)) := by
  by_cases he : i = j ∧ j = k
  · obtain ⟨rfl, rfl⟩ := he
    have h (m' : MetricSpace ι) : kernelAt m' i i i = 0 := by
      letI := m'
      simp [kernelAt, referenceDistance]
    simpa only [h] using (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  · refine (hij.const_mul 2).div ((hij.add hjk).add hki) ?_
    letI := m₀
    change dist i j + dist j k + dist k i ≠ 0
    have h₁ : 0 ≤ dist i j := dist_nonneg
    have h₂ : 0 ≤ dist j k := dist_nonneg
    have h₃ : 0 ≤ dist k i := dist_nonneg
    intro h
    exact he ⟨dist_eq_zero.mp (by linarith), dist_eq_zero.mp (by linarith)⟩

/-- none denotes an ancestor-comparable pair. Some (a,b) names the two
child subtrees of the pair's common ancestor. -/
abbrev BranchPair (ι : Type*) := Option (Finset ι × Finset ι)

def branchPairBalance {ι : Type*} (p : ι → ℝ) (b : BranchPair ι) : ℝ :=
  match b with
  | none => 0
  | some (a,c) => splitBalance (branchMass a p) (branchMass c p)

private theorem branchPair_unit {ι : Type*} (b : BranchPair ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ branchPairBalance p b ∧ branchPairBalance p b ≤ 1 := by
  cases b with
  | none => simp [branchPairBalance]
  | some ac =>
    exact splitBalance_unit (Finset.sum_nonneg (fun i _ => hp i)) (Finset.sum_nonneg (fun i _ => hp i))

private theorem branchMass_limit {ι τ : Type*} [DecidableEq ι] {l : Filter τ} (s a : τ → Finset ι)
    (u a₀ : Finset ι) (p : τ → ι → ℝ) (q : ι → ℝ) (hu : ∀ t, u ⊆ s t)
    (ha : ∀ t, a t ⊆ s t) (hstable : ∀ t, a t ∩ u = a₀) (ha₀ : a₀ ⊆ u)
    (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i ∈ s t, p t i = 1) (hqn : ∑ i ∈ u, q i = 1)
    (hc : ∀ i ∈ u, Tendsto (fun t => p t i) l (nhds (q i))) :
    Tendsto (fun t => branchMass (a t) (p t)) l (nhds (branchMass a₀ q)) := by
  have hkeep := tendsto_finset_sum a₀ (fun i hi => hc i (ha₀ hi))
  have hrare : Tendsto (fun t => 1 - ∑ i ∈ u, p t i) l (nhds 0) := by
    simpa [hqn] using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_finset_sum u hc)
  have hdiff : Tendsto (fun t => ∑ i ∈ a t \ u, p t i) l (nhds 0) := by
    apply squeeze_zero (fun t => Finset.sum_nonneg (fun i _ => hp t i)) _ hrare
    intro t
    rw [← hn t, ← Finset.sum_sdiff_eq_sub (hu t)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff (ha t) (by rfl))
      (fun i _ _ => hp t i)
  have hsplit (t : τ) : (∑ i ∈ a₀, p t i) + (∑ i ∈ a t \ u, p t i) = branchMass (a t) (p t) := by
    rw [← hstable t]
    exact Finset.sum_inter_add_sum_diff _ _ _
  simpa only [hsplit, add_zero] using hkeep.add hdiff

/-- These conditions describe preservation of a surviving pair's branching
relation. Additional rare nodes may join either child subtree. -/
inductive StablePair {ι τ : Type*} [DecidableEq ι] (s : τ → Finset ι) (u : Finset ι)
    (i j : ι) : (τ → BranchPair ι) → BranchPair ι → Prop where
  | comparable : StablePair s u i j (fun _ => none) none
  | split (a b : τ → Finset ι) (a₀ b₀ : Finset ι)
      (ha : ∀ t, a t ⊆ s t) (hb : ∀ t, b t ⊆ s t)
      (ha₀ : a₀ ⊆ u) (hb₀ : b₀ ⊆ u) (hi : i ∈ a₀) (hj : j ∈ b₀)
      (haStable : ∀ t, a t ∩ u = a₀) (hbStable : ∀ t, b t ∩ u = b₀) :
      StablePair s u i j (fun t => some (a t, b t)) (some (a₀, b₀))

private theorem branchPair_limit {ι τ : Type*} [DecidableEq ι] {l : Filter τ}
    (s : τ → Finset ι) (u : Finset ι) (i j : ι) (p : τ → ι → ℝ) (q : ι → ℝ)
    (bt : τ → BranchPair ι) (b₀ : BranchPair ι)
    (hu : ∀ t, u ⊆ s t) (hp : ∀ t x, 0 ≤ p t x) (hn : ∀ t, ∑ x ∈ s t, p t x = 1)
    (hqn : ∑ x ∈ u, q x = 1) (hq : ∀ x ∈ u, 0 < q x)
    (hc : ∀ x ∈ u, Tendsto (fun t => p t x) l (nhds (q x))) (hb : StablePair s u i j bt b₀) :
    Tendsto (fun t => branchPairBalance (p t) (bt t)) l (nhds (branchPairBalance q b₀)) := by
  cases hb with
  | comparable => exact tendsto_const_nhds
  | split a b a₀ b₀ ha hb ha₀ hb₀ hi hj haS hbS =>
    have hA := branchMass_limit s a u a₀ p q hu ha haS ha₀ hp hn hqn hc
    have hB := branchMass_limit s b u b₀ p q hu hb hbS hb₀ hp hn hqn hc
    have hm : 0 < branchMass a₀ q := (hq _ (ha₀ hi)).trans_le
      (Finset.single_le_sum (fun x hx => (hq _ (ha₀ hx)).le) hi)
    have hm' : 0 ≤ branchMass b₀ q := Finset.sum_nonneg (fun x hx => (hq _ (hb₀ hx)).le)
    exact ((hA.const_mul 4).mul hB).div ((hA.add hB).pow 2) (pow_ne_zero _ (by linarith))

/-- Ordered-triple form of B⋆. Half factors from unordered pairs cancel
in the ratio. -/
def stableScore {ι : Type*} (s : Finset ι) (m : MetricSpace ι) (p : ι → ℝ)
    (b : ι → ι → BranchPair ι) : ℝ :=
  tripleMean s p (fun i j k => kernelAt m i j k * branchPairBalance p (b i j)) /
    tripleMean s p (kernelAt m)

private theorem denominator_pos {ι : Type*} (u : Finset ι) (m : MetricSpace ι)
    (q : ι → ℝ) (hq : ∀ x ∈ u, 0 < q x) (i j : ι) (hi : i ∈ u) (hj : j ∈ u) (hne : i ≠ j) :
    0 < tripleMean u q (kernelAt m) := by
  letI := m
  have hd : 0 < dist i j := dist_pos.mpr hne
  have hker : kernelAt m i j i = 1 := by
    simp only [kernelAt, referenceDistance, dist_self, add_zero, dist_comm j i]
    rw [← two_mul, div_self (by positivity)]
  have hmem : (i,j,i) ∈ cube u := Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj,hi⟩⟩
  have hpos : 0 < tripleWeight q (i,j,i) * kernelAt m i j i := by
    rw [hker, mul_one]
    exact mul_pos (mul_pos (hq i hi) (hq j hj)) (hq i hi)
  apply lt_of_lt_of_le hpos
  unfold tripleMean
  apply Finset.single_le_sum (f := fun a => tripleWeight q a * kernelAt m a.1 a.2.1 a.2.2) _ hmem
  intro v hv
  obtain ⟨ha,hbc⟩ := Finset.mem_product.mp hv
  obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
  exact mul_nonneg (mul_nonneg (mul_nonneg (hq _ ha).le (hq _ hb).le) (hq _ hc).le)
    (kernel_unit m _ _ _).1

/-- E07-2 deletion with unbounded rare branch lengths and unboundedly many
rare nodes. Surviving interpoint distances converge in the metric and their
rooted branch memberships are stable. At least two positive nodes survive. -/
theorem stableScore_pruning_limit {ι τ : Type*} [DecidableEq ι] {l : Filter τ}
    (s : τ → Finset ι) (u : Finset ι) (m : τ → MetricSpace ι) (m₀ : MetricSpace ι)
    (p : τ → ι → ℝ) (q : ι → ℝ) (b : τ → ι → ι → BranchPair ι) (b₀ : ι → ι → BranchPair ι)
    (hu : ∀ t, u ⊆ s t) (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i ∈ s t, p t i = 1)
    (hqn : ∑ i ∈ u, q i = 1) (hq : ∀ i ∈ u, 0 < q i)
    (hc : ∀ i ∈ u, Tendsto (fun t => p t i) l (nhds (q i)))
    (hd : ∀ i ∈ u, ∀ j ∈ u, Tendsto (fun t => treeDistance (m t) i j) l (nhds (treeDistance m₀ i j)))
    (hb : ∀ i ∈ u, ∀ j ∈ u, StablePair s u i j (fun t => b t i j) (b₀ i j))
    (hTwo : ∃ i ∈ u, ∃ j ∈ u, i ≠ j) :
    Tendsto (fun t => stableScore (s t) (m t) (p t) (b t)) l (nhds (stableScore u m₀ q b₀)) := by
  have hk (i) (hi : i ∈ u) (j) (hj : j ∈ u) (k) (hk' : k ∈ u) :=
    kernel_limit m m₀ i j k (hd i hi j hj) (hd j hj k hk') (hd k hk' i hi)
  have hβ (i) (hi : i ∈ u) (j) (hj : j ∈ u) :=
    branchPair_limit s u i j p q _ _ hu hp hn hqn hq hc (hb i hi j hj)
  unfold stableScore
  apply Filter.Tendsto.div
  · apply tripleMean_limit s u p q _ _ hu hp hn hqn hc
    · intro t i j k
      obtain ⟨hk0, hk1⟩ := kernel_unit (m t) i j k
      obtain ⟨hb0, hb1⟩ := branchPair_unit (b t i j) (p t) (hp t)
      exact ⟨mul_nonneg hk0 hb0, mul_le_one₀ hk1 hb0 hb1⟩
    · intro i hi j hj k hk'
      exact (hk i hi j hj k hk').mul (hβ i hi j hj)
  · exact tripleMean_limit s u p q _ _ hu hp hn hqn hc (fun t => kernel_unit (m t)) hk
  · obtain ⟨i, hi, j, hj, hij⟩ := hTwo
    exact (denominator_pos u m₀ q hq i j hi hj hij).ne'


/-- Genuine child branches are disjoint and contain the corresponding endpoints. -/
def validBranchPair {ι : Type*} (s : Finset ι) (i j : ι) : BranchPair ι → Prop
  | none => True
  | some (a,b) => a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ i ∈ a ∧ j ∈ b

private theorem split_touching {a b eps : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ eps) (he' : eps ≤ 1) (hcom : 1-eps ≤ a) (hrare : b ≤ eps) :
    splitBalance a b ≤ 4*eps := by
  by_cases hz : a+b = 0
  · simp [splitBalance, hz, he]
  have h1 : b*(1-eps) ≤ eps*a :=
    (mul_le_mul_of_nonneg_right hrare (sub_nonneg.mpr he')).trans (mul_le_mul_of_nonneg_left hcom he)
  have h2 : b ≤ eps*(a+b) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg ha hb)
  have h4 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb : a ≤ a+b) hb
  apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).mpr
  nlinarith

private theorem branch_touching {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (x i j : ι) (b : BranchPair ι) (hx : x ∈ s) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i ∈ s, p i = 1) (hv : validBranchPair s i j b) (hij : i=x ∨ j=x) :
    branchPairBalance p b ≤ 4*(1 - p x) := by
  have hx' : p x ≤ 1 := hn ▸ Finset.single_le_sum (fun i _ => hp i) hx
  have hsmall (a c : Finset ι) (ha : a ⊆ s) (hc : c ⊆ s) (hd : Disjoint a c) (h : x ∈ a) :
      splitBalance (branchMass a p) (branchMass c p) ≤ 4*(1 - p x) := by
    have hsc : c ⊆ s.erase x := by
      intro y hy
      apply Finset.mem_erase.mpr
      exact ⟨fun hxy => Finset.disjoint_left.mp hd h (hxy ▸ hy), hc hy⟩
    have hrare : branchMass c p ≤ ∑ i ∈ s.erase x, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsc (fun i _ _ => hp i)
    have hmass := Finset.sum_erase_add s p hx
    rw [hn] at hmass
    have hcommon : p x ≤ branchMass a p := Finset.single_le_sum (fun i _ => hp i) h
    unfold branchMass at hrare hcommon
    apply split_touching (Finset.sum_nonneg (fun i _ => hp i)) (Finset.sum_nonneg (fun i _ => hp i))
    · linarith
    · linarith [hp x]
    · linarith
    · linarith
  cases b with
  | none => simp only [branchPairBalance]; linarith
  | some ac =>
    obtain ⟨a,c⟩ := ac
    obtain ⟨ha,hc,hd,hi,hj⟩ := hv
    rcases hij with rfl|rfl
    · exact hsmall a c ha hc hd hi
    · change splitBalance (branchMass a p) (branchMass c p) ≤ _
      rw [show splitBalance (branchMass a p) (branchMass c p) =
          splitBalance (branchMass c p) (branchMass a p) by unfold splitBalance; ring]
      exact hsmall c a hc ha hd.symm hj

private theorem triple_mono {ι : Type*} (s : Finset ι) (p : ι → ℝ) (f g : ι → ι → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i j k, f i j k ≤ g i j k) : tripleMean s p f ≤ tripleMean s p g := by
  apply Finset.sum_le_sum
  exact fun v _ => mul_le_mul_of_nonneg_left (h _ _ _) (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))

private theorem triple_product {ι : Type*} (s : Finset ι) (p a b c : ι → ℝ) :
    tripleMean s p (fun i j k => a i*b j*c k) =
      (∑ i ∈ s, p i*a i) * (∑ j ∈ s, p j*b j) * (∑ k ∈ s, p k*c k) := by
  simp only [tripleMean, cube, Finset.sum_product, tripleWeight]
  simp_rw [show ∀ i j k, p i * p j * p k * (a i * b j * c k) =
    (p i*a i) * ((p j*b j)*(p k*c k)) by intros;ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem triple_linear {ι : Type*} (s : Finset ι) (p : ι → ℝ) (a : ℝ)
    (f g : ι → ι → ι → ℝ) :
    tripleMean s p (fun i j k => a * f i j k + g i j k) =
      a * tripleMean s p f + tripleMean s p g := by
  simp only [tripleMean, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem kernel_endpoint {ι : Type*} (m : MetricSpace ι) (i j : ι) (h : i ≠ j) :
    kernelAt m i j i = 1 := by
  letI := m
  have hd : 0 < dist i j := dist_pos.mpr h
  simp only [kernelAt, referenceDistance, dist_self, add_zero, dist_comm j i]
  rw [← two_mul, div_self (by positivity)]

private theorem kernel_other_endpoint {ι : Type*} (m : MetricSpace ι) (i j : ι) (h : i ≠ j) :
    kernelAt m i j j = 1 := by
  letI := m
  have hd : 0 < dist i j := dist_pos.mpr h
  simp only [kernelAt, referenceDistance, dist_self, add_zero, dist_comm j i]
  rw [← two_mul, div_self (by positivity)]

/-- The 5-epsilon bound for the singular limit, uniform in all distances
and in the number of rare nodes. The denominator may equal zero. -/
theorem stableScore_dominant {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : MetricSpace ι)
    (p : ι → ℝ) (b : ι → ι → BranchPair ι) (x : ι) (hx : x ∈ s) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i ∈ s, p i = 1) (hv : ∀ i j, validBranchPair s i j (b i j)) :
    0 ≤ stableScore s m p b ∧ stableScore s m p b ≤ 5*(1-p x) := by
  let hit := fun i : ι => if i = x then (1:ℝ) else 0
  let miss := fun i : ι => 1 - hit i
  let eps := 1-p x
  have hh : (∑ i ∈ s, p i*hit i) = p x := by simp [hit, mul_ite, hx]
  have hmiss : (∑ i ∈ s, p i*miss i) = eps := by simp [miss, mul_sub, Finset.sum_sub_distrib, hh, hn, eps]
  let W := tripleMean s p (kernelAt m)
  let N := tripleMean s p (fun i j k => kernelAt m i j k * branchPairBalance p (b i j))
  have he : 0 ≤ eps := sub_nonneg.mpr (hn ▸ Finset.single_le_sum (fun i _ => hp i) hx)
  have hW : (p x)*eps*(p x) + eps*(p x)*(p x) ≤ W := by
    have hb (i j k : ι) : 1 * (hit i * miss j * hit k) + miss i * hit j * hit k ≤ kernelAt m i j k := by
      by_cases hi : i=x <;> by_cases hj : j=x <;> by_cases hk : k=x <;>
        simp [hit, miss, hi, hj, hk, (kernel_unit m _ _ _).1]
      · rw [kernel_endpoint m x j (Ne.symm hj)]
      · rw [kernel_other_endpoint m i x hi]
    have ht := triple_mono s p _ _ hp hb
    rw [triple_linear, triple_product, triple_product, hh, hmiss, one_mul] at ht
    exact ht
  have hwpos : 0 ≤ W := (add_nonneg (mul_nonneg (mul_nonneg (hp x) he) (hp x))
    (mul_nonneg (mul_nonneg he (hp x)) (hp x))).trans hW
  have hN : N ≤ 4*eps*W + eps^2 := by
    have hb (i j k : ι) :
        kernelAt m i j k * branchPairBalance p (b i j) ≤
          4*eps*kernelAt m i j k + miss i * miss j * 1 := by
      have hk := kernel_unit m i j k
      have hcut (h : i=x ∨ j=x) :=
        mul_le_mul_of_nonneg_left (branch_touching s p x i j (b i j) hx hp hn (hv i j) h) hk.1
      by_cases hi : i=x
      · simpa [mul_comm, eps, miss, hit, hi] using hcut (Or.inl hi)
      by_cases hj : j=x
      · simpa [mul_comm, eps, miss, hit, hj] using hcut (Or.inr hj)
      have hβ := branchPair_unit (b i j) p hp
      have h1 := mul_le_one₀ hk.2 hβ.1 hβ.2
      simp only [miss, hit, if_neg hi, if_neg hj, sub_zero, mul_one]
      linarith [mul_nonneg (by positivity : 0 ≤ 4*eps) hk.1]
    have ht := triple_mono s p _ _ hp hb
    rw [triple_linear, triple_product, hmiss] at ht
    simpa [W, N, pow_two, hn] using ht
  have hNW : N ≤ W := by
    apply triple_mono s p _ _ hp
    intro i j k
    exact mul_le_of_le_one_right (kernel_unit m i j k).1 (branchPair_unit _ p hp).2
  change 0 ≤ N/W ∧ N/W ≤ _
  have hN0 : 0 ≤ N := by
    apply Finset.sum_nonneg
    exact fun v _ => mul_nonneg (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))
      (mul_nonneg (kernel_unit m _ _ _).1 (branchPair_unit _ p hp).1)
  constructor
  · exact div_nonneg hN0 hwpos
  · by_cases hw : W=0
    · simpa [hw,eps] using (show 0 ≤ 5*eps by positivity)
    apply (div_le_iff₀ (lt_of_le_of_ne hwpos (Ne.symm hw))).mpr
    change N ≤ 5*eps*W
    by_cases hlarge : 1 ≤ 5*eps
    · exact hNW.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlarge hwpos)
    · have hlargeAtom : 4/5 ≤ p x := by dsimp [eps] at hlarge; linarith
      have hs : 1 ≤ 2*(p x)^2 := by nlinarith [sq_nonneg (p x - 4/5)]
      have hrare : eps ≤ W := by nlinarith [mul_nonneg he (sub_nonneg.mpr hs)]
      nlinarith [mul_le_mul_of_nonneg_left hrare he]

/-- Singular deletion limit. All tree distances, branch memberships and
the number of rare nodes may vary. Only one label retains positive mass. -/
theorem stableScore_singleton_limit {ι τ : Type*} [DecidableEq ι] {l : Filter τ}
    (s : τ → Finset ι) (m : τ → MetricSpace ι) (p : τ → ι → ℝ)
    (b : τ → ι → ι → BranchPair ι) (x : ι) (hx : ∀ t, x ∈ s t)
    (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i ∈ s t, p t i = 1)
    (hv : ∀ t i j, validBranchPair (s t) i j (b t i j))
    (hc : Tendsto (fun t => p t x) l (nhds 1)) :
    Tendsto (fun t => stableScore (s t) (m t) (p t) (b t)) l (nhds 0) := by
  have hz : Tendsto (fun t => 5*(1-p t x)) l (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hc).const_mul 5
  have hb (t : τ) := stableScore_dominant (s t) (m t) (p t) (b t) x (hx t) (hp t) (hn t) (hv t)
  exact squeeze_zero (fun t => (hb t).1) (fun t => (hb t).2) hz

end TreeInference
end
