import ExtensionInferencePruning

/-! A rooted weighted tree presented by child-index addresses.  A finite set
of labelled nodes spans its prefix tree and can contain internal nodes and
the root. Edge lengths are evaluated at their child addresses. -/
namespace TreeInference.Addressed
open Finset Filter
noncomputable section
abbrev Address := List ℕ

def pathEdges (x : Address) := x.inits.toFinset

@[simp] theorem mem_pathEdges (a x : Address) : a ∈ pathEdges x ↔ a <+: x := by
  simp [pathEdges,List.mem_inits]

def coordinate (length : Address → ℝ) (x e : Address) := if e <+: x then length e else 0

/-- Sum of the lengths of edges belonging to exactly one rooted path. The
root coordinate is constant and cancels for every pair. -/
def treePathLength (length : Address → ℝ) (x y : Address) : ℝ :=
  ∑ e ∈ pathEdges x ∪ pathEdges y, |coordinate length x e-coordinate length y e|

private theorem extend_sum {s : Finset Address} (length : Address → ℝ) (x y : Address)
    (hs : pathEdges x ∪ pathEdges y ⊆ s) :
    treePathLength length x y = ∑ e ∈ s, |coordinate length x e-coordinate length y e| := by
  apply sum_subset hs
  intro e _ he
  simp only [mem_union,mem_pathEdges,not_or] at he
  simp [coordinate,he.1,he.2]

theorem pathLength_triangle (length : Address → ℝ) (x y z : Address) :
    treePathLength length x z ≤ treePathLength length x y + treePathLength length y z := by
  let s := pathEdges x ∪ pathEdges y ∪ pathEdges z
  have hx : pathEdges x ⊆ s := fun a ha => mem_union_left _ (mem_union_left _ ha)
  have hy : pathEdges y ⊆ s := fun a ha => mem_union_left _ (mem_union_right _ ha)
  have hz : pathEdges z ⊆ s := fun a ha => mem_union_right _ ha
  rw [extend_sum length x z (union_subset hx hz),extend_sum length x y (union_subset hx hy),
    extend_sum length y z (union_subset hy hz),←sum_add_distrib]
  exact sum_le_sum (fun e _ => abs_sub_le _ _ _)

theorem pathLength_comm (length : Address → ℝ) (x y : Address) :
    treePathLength length x y = treePathLength length y x := by
  unfold treePathLength
  rw [union_comm]
  exact sum_congr rfl (fun _ _ => abs_sub_comm _ _)

private theorem endpoint_separates (length : Address → ℝ) (hpos : ∀ e, e ≠ [] → 0<length e)
    (x y : Address) (h : ¬ x <+: y) : 0<treePathLength length x y := by
  have hne : x≠[] := by rintro rfl;exact h (by simp)
  unfold treePathLength
  apply sum_pos'
  · intro e _;exact abs_nonneg _
  · refine ⟨x,mem_union_left _ ((mem_pathEdges _ _).mpr (List.prefix_refl _)),?_⟩
    simp [coordinate,h,abs_of_pos (hpos _ hne),hpos _ hne]

def metric (length : Address → ℝ) (hp : ∀ e, e ≠ [] → 0<length e) : MetricSpace Address where
  dist := treePathLength length
  dist_self := by intro x;simp [treePathLength]
  dist_comm := pathLength_comm length
  dist_triangle := pathLength_triangle length
  eq_of_dist_eq_zero := by
    intro x y h
    by_cases ha : x <+: y
    · by_cases hb : y <+: x
      · exact ha.eq_of_length_le hb.length_le
      · exact False.elim ((endpoint_separates length hp y x hb).ne' ((pathLength_comm _ _ _).trans h))
    · exact False.elim ((endpoint_separates length hp x y ha).ne' h)

/-- First unequal child indices after the common prefix give the two branches
immediately below the LCA. An endpoint on the other path gives no branches. -/
def splitPaths : Address → Address → Option (Address × Address)
  | [],_ | _,[] => none
  | a::x,b::y => if a=b then (splitPaths x y).map (fun (i,j) => (a::i,a::j))
                 else some ([a],[b])

structure SplitSpec (x y i j : Address) : Prop where
  leftPrefix : i <+: x
  rightPrefix : j <+: y
  siblings : ∃ r u v, u≠v ∧ i=r++[u] ∧ j=r++[v]
  exclusive : ∀ z, i <+: z → j <+: z → False

theorem splitPaths_spec (x y : Address) :
    match splitPaths x y with
    | none => x <+: y ∨ y <+: x
    | some (i,j) => SplitSpec x y i j := by
  induction x generalizing y with
  | nil => simp [splitPaths]
  | cons a x ih =>
    cases y with
    | nil => simp [splitPaths]
    | cons b y =>
      by_cases he : a=b
      · subst b
        have ho := ih y
        cases h : splitPaths x y with
        | none => simpa [splitPaths,h,List.cons_prefix_cons] using (show x <+: y ∨ y <+: x by simpa [h] using ho)
        | some p =>
          obtain ⟨i,j⟩ := p
          have hs : SplitSpec x y i j := by simpa [h] using ho
          simp only [splitPaths,↓reduceIte,h,Option.map_some]
          refine ⟨List.cons_prefix_cons.mpr ⟨rfl,hs.leftPrefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl,hs.rightPrefix⟩,?_,?_⟩
          · obtain ⟨r,u,v,hu,rfl,rfl⟩ := hs.siblings
            exact ⟨a::r,u,v,hu,rfl,rfl⟩
          · intro z hi hj
            cases z with
            | nil => simp at hi
            | cons c z => exact hs.exclusive z (List.cons_prefix_cons.mp hi).2 (List.cons_prefix_cons.mp hj).2
      · simp only [splitPaths,he,↓reduceIte]
        refine ⟨by simp, by simp, ⟨[],a,b,he,rfl,rfl⟩,?_⟩
        intro z hi hj
        cases z with
        | nil => simp at hi
        | cons c z => exact he ((List.cons_prefix_cons.mp hi).1.trans (List.cons_prefix_cons.mp hj).1.symm)

def descendants (nodes : Finset Address) (r : Address) := nodes.filter (fun x => r <+: x)

def branches (nodes : Finset Address) (x y : Address) : BranchPair Address :=
  if x ∈ nodes ∧ y ∈ nodes then
    (splitPaths x y).map (fun (a,b) => (descendants nodes a,descendants nodes b))
  else none

theorem branches_valid (nodes : Finset Address) (x y : Address) :
    validBranchPair nodes x y (branches nodes x y) := by
  by_cases hm : x∈nodes ∧ y∈nodes
  · simp only [branches,hm,↓reduceIte]
    cases h : splitPaths x y with
    | none => trivial
    | some p =>
      obtain ⟨a,b⟩ := p
      have hs : SplitSpec x y a b := by simpa [h] using splitPaths_spec x y
      exact ⟨filter_subset _ _,filter_subset _ _,disjoint_left.mpr (fun z hz hz' =>
        hs.exclusive _ (mem_filter.mp hz).2 (mem_filter.mp hz').2),
        mem_filter.mpr ⟨hm.1,hs.leftPrefix⟩,mem_filter.mpr ⟨hm.2,hs.rightPrefix⟩⟩
  · simp [branches,hm,validBranchPair]

theorem inherited_split {τ : Type*} (s : τ → Finset Address) (u : Finset Address) (hu : ∀ t, u ⊆ s t)
    (i j : Address) (hi : i∈u) (hj : j∈u) :
    StablePair s u i j (fun t => branches (s t) i j) (branches u i j) := by
  simp only [branches,hi,hj,hu _ hi,hu _ hj,and_self,↓reduceIte]
  cases h : splitPaths i j with
  | none => exact StablePair.comparable
  | some p =>
    obtain ⟨a,b⟩ := p
    have hs : SplitSpec i j a b := by simpa [h] using splitPaths_spec i j
    have hrestrict (t) (v : Address) :
        descendants (s t) v ∩ u = descendants u v := by
      ext x
      simp only [descendants,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu t h.1,h.2⟩,h.1⟩⟩
    exact StablePair.split (fun t => descendants (s t) a) (fun t => descendants (s t) b)
      (descendants u a) (descendants u b) (fun _ => filter_subset _ _) (fun _ => filter_subset _ _)
      (filter_subset _ _) (filter_subset _ _) (mem_filter.mpr ⟨hi,hs.leftPrefix⟩)
      (mem_filter.mpr ⟨hj,hs.rightPrefix⟩) (fun t => hrestrict t a) (fun t => hrestrict t b)

def score (s : Finset Address) (length : Address → ℝ) (hp : ∀ e, e≠[] → 0<length e)
    (p : Address → ℝ) := stableScore s (metric length hp) p (branches s)

/-- From labelled paths and lengths alone. No branch-side table or separately
postulated metric is required. Rare addresses and their lengths are unrestricted. -/
theorem pruning_limit {τ : Type*} {l : Filter τ} (s : τ → Finset Address) (u : Finset Address)
    (length : τ → Address → ℝ) (len₀ : Address → ℝ)
    (hLen : ∀ t e, e≠[] → 0<length t e) (h₀ : ∀ e, e≠[] → 0<len₀ e)
    (p : τ → Address → ℝ) (q : Address → ℝ) (hu : ∀ t, u ⊆ s t)
    (hp : ∀ t i, 0≤p t i) (hn : ∀ t, ∑ i ∈ s t, p t i=1)
    (hqn : ∑ i ∈ u, q i=1) (hq : ∀ i∈u, 0<q i)
    (hc : ∀ i∈u, Tendsto (fun t => p t i) l (nhds (q i)))
    (hd : ∀ i∈u, ∀ j∈u, Tendsto (fun t => treePathLength (length t) i j) l (nhds (treePathLength len₀ i j)))
    (hTwo : ∃ i∈u, ∃ j∈u, i≠j) :
    Tendsto (fun t => score (s t) (length t) (hLen t) (p t)) l (nhds (score u len₀ h₀ q)) :=
  stableScore_pruning_limit s u _ _ p q _ _ hu hp hn hqn hq hc hd
    (fun i hi j hj => inherited_split s u hu i j hi hj) hTwo

theorem dominant (s : Finset Address) (length : Address → ℝ) (h : ∀ e, e≠[] → 0<length e)
    (p : Address → ℝ) (x : Address) (hx : x∈s) (hp : ∀ i, 0≤p i) (hn : ∑ i∈s, p i=1) :
    0≤score s length h p ∧ score s length h p ≤ 5*(1-p x) :=
  stableScore_dominant s _ p _ x hx hp hn (branches_valid s)

theorem tripleMean_as_sums {α} (s : Finset α) (p : α→ℝ) (f : α→α→α→ℝ) :
    tripleMean s p f = ∑ i∈s, ∑ j∈s, ∑ k∈s, p i*p j*p k*f i j k := by
  change (∑ v ∈ s ×ˢ (s ×ˢ s), p v.1*p v.2.1*p v.2.2*f v.1 v.2.1 v.2.2) = _
  simp only [sum_product]

/-- A zero-mass deletion at the same labelled addresses leaves both numerator
and denominator unchanged, also when both are zero. -/
theorem prune_empty (s u : Finset Address) (length : Address→ℝ) (h : ∀ e, e≠[] → 0<length e)
    (p : Address→ℝ) (hu : u ⊆ s) (hz : ∀ v ∈ s, v ∉ u → p v=0) :
    score s length h p = score u length h p := by
  have hr (a : Address) : branchMass (descendants u a) p = branchMass (descendants s a) p := by
    apply sum_subset (filter_subset_filter _ hu)
    intro x hs hn
    apply hz _ (mem_filter.mp hs).1
    exact fun hx => hn (mem_filter.mpr ⟨hx,(mem_filter.mp hs).2⟩)
  have hb (i j : Address) (hi : i∈u) (hj : j∈u) :
      branchPairBalance p (branches s i j) = branchPairBalance p (branches u i j) := by
    simp only [branches,hi,hj,hu hi,hu hj,and_self,↓reduceIte]
    cases splitPaths i j with
    | none => rfl
    | some ab => simp [branchPairBalance,←hr]
  have restrict (f : Address→Address→Address→ℝ) :
      tripleMean s p f = tripleMean u p f := by
    let g := fun v : Address × Address × Address => p v.1*p v.2.1*p v.2.2*f v.1 v.2.1 v.2.2
    change (∑ v ∈ s ×ˢ (s ×ˢ s),g v) = ∑ v ∈ u ×ˢ (u ×ˢ u),g v
    symm
    apply sum_subset (product_subset_product hu (product_subset_product hu hu))
    rintro ⟨i,j,k⟩ hs hn
    simp only [mem_product] at hs hn
    by_cases hi : i∈u
    · by_cases hj : j∈u
      · have hk : k∉u := fun h => hn ⟨hi,hj,h⟩
        simp [g,hz k hs.2.2 hk]
      · simp [g,hz j hs.2.1 hj]
    · simp [g,hz i hs.1 hi]
  unfold score stableScore
  rw [restrict, restrict (kernelAt _)]
  congr 1
  simp only [tripleMean_as_sums]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [hb i j hi hj]

end
end TreeInference.Addressed
