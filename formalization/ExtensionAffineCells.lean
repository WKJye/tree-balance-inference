import ExtensionSamplingPatterns
import ExtensionHiddenAtom

/-! E07-5. Exact finite-sample correction with an affine observation channel.
The count distribution comes directly from independent observed cell labels. -/
namespace TreeInference.Sampling.AffineCells
open Finset
noncomputable section

def probability (r : ℝ) (b : Bool) := if b then r else 1-r

def bernoulli (r : ℝ) : ℕ → (ℝ→ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => r*bernoulli r n (fun x => f (x+1))+(1-r)*bernoulli r n f

theorem count_law (r : ℝ) (n : ℕ) (f : ℝ→ℝ) :
    draws univ (probability r) n (fun z => f (z.count true))=bernoulli r n f := by
  induction n generalizing f with
  | zero => simp [draws,bernoulli]
  | succ n ih =>
    simp only [draws,Fintype.sum_bool,probability,bernoulli,List.count_cons_self,
      List.count_cons_of_ne (by decide : false≠true),Nat.cast_add,Nat.cast_one]
    rw [ih (fun x => f (x+1)),ih]
    simp

theorem quadratic_count (r : ℝ) (n : ℕ) (A B C : ℝ) :
    bernoulli r n (fun x => A*x^2+B*x+C)=
      A*((n:ℝ)*(n-1)*r^2+n*r)+B*n*r+C := by
  induction n generalizing A B C with
  | zero => simp [bernoulli]
  | succ n ih =>
    rw [bernoulli,show (fun x : ℝ => A*(x+1)^2+B*(x+1)+C)=
        (fun x => A*x^2+(2*A+B)*x+(A+B+C)) by funext x;ring,ih,ih]
    push_cast
    ring

theorem quadratic_frequency (r : ℝ) (n : ℕ) (hn : 0<n) (A B C : ℝ) :
    bernoulli r n (fun x => A*(x/n)^2+B*(x/n)+C)=A*(r^2+r*(1-r)/n)+B*r+C := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [show (fun x : ℝ => A*(x/n)^2+B*(x/n)+C)=(fun x => (A/n^2)*x^2+(B/n)*x+C) by
    funext x;ring,quadratic_count]
  field_simp
  ring

def corrected (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let r := x/n
  let u := (r-a)/b
  4*(u*(1-u)+r*(1-r)/(((n:ℝ)-1)*b^2))

/-- For observed success probability a+b*u, raw frequency is used without
clipping. Applies to direct cell counts and to a private heterozygous marker. -/
theorem unbiased_affine (u a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 1<n) :
    draws univ (probability (a+b*u)) n (fun z => corrected a b n (z.count true)) = 4*u*(1-u) := by
  rw [count_law]
  let d := ((n:ℝ)-1)*b^2
  let A := -4/b^2-4/d
  let B := 4/b+8*a/b^2+4/d
  let C := -4*a/b-4*a^2/b^2
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have hn0 : (n:ℝ)≠0 := by linarith
  have hn1 : (n:ℝ)-1≠0 := by linarith
  have hd : d≠0 := mul_ne_zero hn1 (pow_ne_zero 2 hb)
  have hpoly : corrected a b n = fun x => A*(x/n)^2+B*(x/n)+C := by
    funext x
    unfold corrected
    change 4*((x/n-a)/b*(1-(x/n-a)/b)+(x/n)*(1-x/n)/d)=_
    dsimp only [A,B,C]
    field_simp [hb,hd,hn0]
    ring
  rw [hpoly,quadratic_frequency _ _ (by omega)]
  dsimp only [A,B,C,d]
  field_simp [hb,hn1,hn0]
  ring

open TreeInference.Addressed

private theorem two_balance (i j : Address) (hc : ¬ (i <+: j ∨ j <+: i)) (p : Address→ℝ) :
    branchPairBalance p (branches {i,j} i j)=splitBalance (p i) (p j) := by
  have hv := branches_valid {i,j} i j
  cases h : branches {i,j} i j with
  | none =>
    have hn : splitPaths i j=none := by simpa [branches] using h
    exact (hc (by simpa [hn] using splitPaths_spec i j)).elim
  | some v =>
    obtain ⟨a,b⟩ := v
    rw [h] at hv
    obtain ⟨ha,hb,hd,hi,hj⟩ := hv
    have ea : a={i} := by
      ext x;simp only [mem_singleton]
      constructor
      · intro hx
        rcases mem_insert.mp (ha hx) with h|h
        · exact h
        · obtain rfl : x=j := mem_singleton.mp h
          exact (disjoint_left.mp hd hx hj).elim
      · rintro rfl;exact hi
    have eb : b={j} := by
      ext x;simp only [mem_singleton]
      constructor
      · intro hx
        rcases mem_insert.mp (hb hx) with h|h
        · subst x;exact (disjoint_left.mp hd hi hx).elim
        · exact mem_singleton.mp h
      · rintro rfl;exact hj
    simp [ea,eb,branchPairBalance,branchMass]

/-- Two incomparable support addresses in an arbitrary positive metric tree.
At a boundary abundance the score is zero by its original totalized ratio. -/
theorem two_leaf_score (i j : Address) (hc : ¬ (i <+: j ∨ j <+: i)) (p : Address→ℝ)
    (hn : p i+p j=1) (l : Address→ℝ) (hl : ∀e,e≠[]→0<l e) :
    score {i,j} l hl p=4*p i*p j := by
  let s : Finset Address := {i,j}
  let m := metric l hl
  have hne : i≠j := by rintro rfl;exact hc (Or.inl (List.prefix_refl _))
  have mass : ∑v∈s,p v=1 := by simpa [s,hne] using hn
  have base := HiddenAtom.finite_denominator s m p mass
  have W : tripleMean s p (kernelAt m)=2*p i*p j := by
    simp [s,hne] at base
    change tripleMean {i,j} p (kernelAt m)=2*p i*p j
    rw [show p j=1-p i by linarith] at base ⊢
    nlinarith only [base]
  have zero (x z : Address) : kernelAt m x x z=0 := by
    letI := m
    simp [kernelAt,referenceDistance]
  have one : splitBalance (p i) (p j)=4*p i*p j := by simp [splitBalance,hn]
  have rev : branchPairBalance p (branches s j i)=4*p i*p j := by
    have eq : s=({j,i} : Finset Address) := by ext x;simp [s,or_comm]
    rw [eq,two_balance j i (fun h => hc h.symm)]
    simp [splitBalance,show p j+p i=1 by linarith];ring
  have fac : tripleMean s p (fun x y z => kernelAt m x y z * branchPairBalance p (branches s x y)) =
      tripleMean s p (kernelAt m)*(4*p i*p j) := by
    simp only [tripleMean_as_sums,sum_mul]
    apply sum_congr rfl;intro x hx
    apply sum_congr rfl;intro y hy
    apply sum_congr rfl;intro z _
    simp only [s,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simp [zero]
    · simp only [s,two_balance _ _ hc,one];ring
    · rw [rev];ring
    · simp [zero]
  change _ / tripleMean s p (kernelAt m)=_
  rw [fac,W]
  by_cases hz : 2*p i*p j=0
  · rw [hz];simp only [zero_mul,zero_div];nlinarith only [hz]
  · field_simp

theorem unbiased_tree_score (i j : Address) (hc : ¬ (i <+: j ∨ j <+: i))
    (p : Address→ℝ) (hs : p i+p j=1) (l : Address→ℝ) (hl : ∀e,e≠[]→0<l e)
    (a b : ℝ) (hb : b≠0) (n : ℕ) (hn : 1<n) :
    draws univ (probability (a+b*p i)) n (fun z => corrected a b n (z.count true))=score {i,j} l hl p := by
  rw [unbiased_affine _ _ _ hb _ hn,two_leaf_score i j hc p hs l hl,show 1-p i=p j by linarith]

end
end TreeInference.Sampling.AffineCells
