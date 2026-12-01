import ExtensionMissedSampling

/-! Sampling-pattern estimation and the two-tree nonidentifiability bound
for independent, potentially repeated labels. -/
namespace TreeInference.Sampling.Patterns
open Finset
noncomputable section

def select {α} : List Bool → List α → List α
  | [],_ | _,[] => []
  | true::m,x::z => x::select m z
  | false::m,_::z => select m z

/-- A fixed subset of individual indices has precisely the original product
law at its own size, even when chance assigns identical labels to individuals. -/
theorem restriction {α} (s : Finset α) (p : α→ℝ) (h1 : ∑ i∈s,p i=1)
    (m : List Bool) (f : List α→ℝ) :
    draws s p m.length (fun z => f (select m z))=draws s p (m.count true) f := by
  induction m generalizing f with
  | nil => rfl
  | cons b m ih =>
    cases b with
    | false =>
      simp [draws,select,ih,←sum_mul,h1]
    | true =>
      simp only [List.length_cons,List.count_cons_self,draws,select]
      apply sum_congr rfl
      intro i hi
      rw [ih (fun z => f (i::z))]

def sizedMasks : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (sizedMasks n).image (List.cons false) ∪ (sizedMasks n).image (List.cons true)

theorem mem_sizedMasks (n : ℕ) (m : List Bool) : m∈sizedMasks n ↔ m.length=n := by
  induction n generalizing m with
  | zero => simp [sizedMasks]
  | succ n ih =>
    cases m with
    | nil => simp [sizedMasks]
    | cons b m => cases b <;> simp [sizedMasks,ih]

def masks (n k : ℕ) := (sizedMasks n).filter (fun m => m.count true=k)

theorem mem_masks (n k : ℕ) (m : List Bool) : m∈masks n k ↔ m.length=n ∧ m.count true=k := by
  simp [masks,mem_sizedMasks]

theorem nonempty_masks (n k : ℕ) (hk : k≤n) : (masks n k).Nonempty := by
  refine ⟨List.replicate k true ++ List.replicate (n-k) false,?_⟩
  rw [mem_masks]
  simp [Nat.add_sub_of_le hk,List.count_eq_zero]

private theorem draws_sum {α β} (s : Finset α) (p : α→ℝ) (n : ℕ) (w : Finset β) (f : β→List α→ℝ) :
    draws s p n (fun z => ∑ m∈w,f m z)=∑ m∈w,draws s p n (f m) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws,ih,mul_sum]
    exact sum_comm

private theorem draws_div {α} (s : Finset α) (p : α→ℝ) (n : ℕ) (f : List α→ℝ) (d : ℝ) :
    draws s p n (fun z => f z/d)=draws s p n f / d := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [draws,ih,←mul_div_assoc,←sum_div]

def uStatistic {α} (n k : ℕ) (f : List α→ℝ) (z : List α) : ℝ :=
  (∑ m∈masks n k, f (select m z))/(masks n k).card

theorem unbiased {α} (s : Finset α) (p : α→ℝ) (h1 : ∑i∈s,p i=1)
    (n k : ℕ) (hk : k≤n) (f : List α→ℝ) :
    draws s p n (uStatistic n k f)=draws s p k f := by
  unfold uStatistic
  rw [draws_div,draws_sum]
  have all : ∀m∈masks n k,draws s p n (fun z => f (select m z))=draws s p k f := by
    intro m hm
    obtain ⟨hL,hK⟩ := (mem_masks n k m).mp hm
    simpa only [hL,hK] using restriction s p h1 m f
  rw [sum_congr rfl all,sum_const,nsmul_eq_mul]
  have pos : 0<((masks n k).card:ℝ) := by exact_mod_cast (card_pos.mpr (nonempty_masks n k hk))
  field_simp

private theorem monotone_draws {α} (s : Finset α) (p : α→ℝ) (hp : ∀i∈s,0≤p i)
    (n : ℕ) (f g : List α→ℝ) (h : ∀z,f z≤g z) : draws s p n f≤draws s p n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih => exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ _ (fun z => h (i::z))) (hp i hi)

private theorem add_draws {α} (s : Finset α) (p : α→ℝ) (n : ℕ) (f g : List α→ℝ) :
    draws s p n (fun z => f z+g z)=draws s p n f+draws s p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [draws,ih,mul_add,sum_add_distrib]

/-- A classifier's probability of choosing the second tree can be any number
in [0,1]. With equal priors, its error is at least half the probability of
drawing only labels for which the two induced observations agree. -/
theorem testing_lower_bound {α β} [DecidableEq α] (s u : Finset α) (p : α→ℝ)
    (hu : u⊆s) (hp : ∀i∈s,0≤p i) (n : ℕ) (obs₀ obs₁ : List α→β)
    (same : ∀z, (∀i∈z,i∈u) → obs₀ z=obs₁ z) (g : β→ℝ) (hg : ∀v,0≤g v ∧ g v≤1) :
    (∑ i∈u,p i)^n/2 ≤
      (draws s p n (fun z => g (obs₀ z))+draws s p n (fun z => 1-g (obs₁ z)))/2 := by
  have H := monotone_draws s p hp n (fun z => if ∀i∈z,i∈u then (1:ℝ) else 0)
    (fun z => g (obs₀ z)+(1-g (obs₁ z))) (by
      intro z
      change (if ∀i∈z,i∈u then (1:ℝ) else 0) ≤ g (obs₀ z)+(1-g (obs₁ z))
      split
      · rename_i h;rw [same z h];linarith
      · linarith [(hg (obs₀ z)).1,(hg (obs₁ z)).2])
  rw [survivor_event s u p hu n (fun _ => 1),draws_const,mul_one,add_draws] at H
  linarith

def allHit {α} [DecidableEq α] (a b c : Finset α) (z : List α) : ℝ :=
  if (∃ i∈z,i∈a) ∧ (∃ i∈z,i∈b) ∧ (∃ i∈z,i∈c) then 1 else 0

/-- Three specified child subtrees, each of population mass at least η, are
all represented with probability at least 1-3(1-η)^n. The union bound
also holds for arbitrary finite label sets. -/
theorem three_detected {α} [DecidableEq α] (s a b c : Finset α) (p : α→ℝ)
    (hp : ∀i∈s,0≤p i) (hn : ∑i∈s,p i=1) (η : ℝ)
    (ha : a⊆s) (hb : b⊆s) (hc : c⊆s)
    (ma : η≤∑i∈a,p i) (mb : η≤∑i∈b,p i) (mc : η≤∑i∈c,p i) (n : ℕ) :
    1-3*(1-η)^n ≤ draws s p n (allHit a b c) := by
  let miss (v : Finset α) (z : List α) : ℝ := if ∀i∈z,i∈s\v then 1 else 0
  have bound (v : Finset α) (hv : v⊆s) (hm : η≤∑i∈v,p i) :
      draws s p n (miss v) ≤ (1-η)^n := by
    change draws s p n (fun z => if ∀i∈z,i∈s\v then 1 else 0) ≤ _
    rw [survivor_event s (s\v) p sdiff_subset n (fun _ => 1),draws_const,mul_one]
    apply pow_le_pow_left₀ (sum_nonneg (fun i hi => hp i (mem_sdiff.mp hi).1))
    rw [sum_sdiff_eq_sub hv,hn];linarith
  let good (z : List α) : ℝ := if ∀i∈z,i∈s then 1 else 0
  have total : draws s p n good=1 := by
    change draws s p n (fun z => if ∀i∈z,i∈s then 1 else 0)=1
    rw [survivor_event s s p (by rfl) n (fun _ => 1),draws_const,hn];simp
  have h := monotone_draws s p hp n good (fun z => allHit a b c z+(miss a z+miss b z+miss c z)) (by
    intro z
    by_cases hz : ∀i∈z,i∈s
    · have missed (v : Finset α) : (∀i∈z,i∈s\v) ↔ ¬∃i∈z,i∈v := by
        simp only [mem_sdiff,not_exists,not_and]
        exact ⟨fun h i hi => (h i hi).2,fun h i hi => ⟨hz i hi,h i hi⟩⟩
      simp only [good,if_pos hz,allHit,miss,missed]
      by_cases A : ∃i∈z,i∈a <;> by_cases B : ∃i∈z,i∈b <;> by_cases C : ∃i∈z,i∈c <;>
        simp only [A,B,C,not_false_eq_true,not_true_eq_false,true_and,false_and,↓reduceIte] <;> norm_num
    · simp only [good,hz,↓reduceIte]
      unfold allHit miss
      split_ifs <;> norm_num)
  rw [total,add_draws,add_draws,add_draws] at h
  linarith [bound a ha ma,bound b hb mb,bound c hc mc]

end
end TreeInference.Sampling.Patterns
