import ExtensionAssignment

/-! Two-stage design of E04: first sample a labelled shape, then randomly
place a fixed weight vector. The finite shape law may be PDA, Yule, or another
specified distribution. -/
namespace TreeInference.Assignment
open Finset Equiv
noncomputable section

def mixture {τ α : Type*} [Fintype τ] [Fintype α] (π : τ→ℝ) (f : τ→α→ℝ) :=
  ∑ t, π t*average (f t)

def expected {τ : Type*} [Fintype τ] (π : τ→ℝ) (f : τ→ℝ) := ∑ t,π t*f t

private theorem expected_scale {τ} [Fintype τ] (π f : τ→ℝ) (a : ℝ) :
    expected π (fun t => a*f t) = a*expected π f := by
  unfold expected
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem avg_shift {α} [Fintype α] [Nonempty α] (f : α→ℝ) (c : ℝ) :
    average (fun i => (f i-c)^2)=average (fun i => (f i-average f)^2)+(average f-c)^2 := by
  have hc : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hterm (i) : (f i-c)^2=(f i-average f)^2+(2*(average f-c)*f i+(c^2-(average f)^2)) := by ring
  simp only [hterm,average,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp [hc]
  ring

/-- Finite law of total variance, for any nonlinear score on a shape and a
within-shape randomization. The second moment is centered at any scalar c. -/
theorem shape_variance_decomposition {τ α : Type*} [Fintype τ] [Fintype α] [Nonempty α]
    (π : τ→ℝ) (f : τ→α→ℝ) (c : ℝ) :
    mixture π (fun t i => (f t i-c)^2) =
      expected π (fun t => (average (f t)-c)^2) +
      expected π (fun t => average (fun i => (f t i-average (f t))^2)) := by
  simp only [mixture,expected,avg_shift (c:=c),mul_add,sum_add_distrib,add_comm]

def sackin {n} (d : Fin n→ℝ) := ∑ i, d i

def depthSpread {n} (d : Fin n→ℝ) := average (fun i => (d i-average d)^2)

/-- The mean of the weighted depth is the mean abundance times the expected
unweighted Sackin depth over the random shapes. -/
theorem topology_dot_mean {τ} [Fintype τ] {n : ℕ} (hn : 0<n) (π : τ→ℝ) (w : Fin n→ℝ)
    (d : τ→Fin n→ℝ) :
    mixture π (fun t => dot w (d t)) = average w * expected π (fun t => sackin (d t)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mixture,expected,dot_mean,Fintype.card_fin,mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [average,sackin,Fintype.card_fin]
  field_simp [hn']
  ring

/-- Both terms of the E04 shape/placement variance formula, with no
independence assumption concerning leaf depths on the same random tree. -/
theorem topology_dot_variance {τ} [Fintype τ] {n : ℕ} (hn : 1<n) (π : τ→ℝ) (w : Fin n→ℝ)
    (d : τ→Fin n→ℝ) :
    let Ew := average w
    let S := fun t => sackin (d t)
    let E := mixture π (fun t => dot w (d t))
    mixture π (fun t σ => (dot w (d t) σ - E)^2) =
      Ew^2*expected π (fun t => (S t-expected π S)^2) +
      ((n:ℝ)*(∑ i,(w i-Ew)^2)/((n:ℝ)-1))*expected π (fun t => depthSpread (d t)) := by
  dsimp only
  rw [shape_variance_decomposition]
  have hn0 : 0<n := by omega
  have hn' : (0:ℝ)<n := by exact_mod_cast hn0
  have hs (t : τ) : average (dot w (d t))=average w*sackin (d t) := by
    rw [dot_mean]
    simp only [average,sackin,Fintype.card_fin]
    field_simp [hn'.ne']
  rw [topology_dot_mean hn0]
  congr 1
  · rw [←expected_scale π _ ((average w)^2)]
    apply congrArg (expected π)
    funext t
    rw [hs]
    ring
  · rw [←expected_scale π _ ((n:ℝ)*(∑ i,(w i-average w)^2)/((n:ℝ)-1))]
    apply congrArg (expected π)
    funext t
    rw [dot_variance w _ (by simpa only [Fintype.card_fin] using hn)]
    simp only [Fintype.card_fin]
    let U := ∑ i,(w i-average w)^2
    let V := ∑ i,(d t i-average (d t))^2
    change U*V/((n:ℝ)-1)=((n:ℝ)*U/((n:ℝ)-1))*(V/Fintype.card (Fin n))
    rw [Fintype.card_fin]
    have hn2 : (1:ℝ)<n := by exact_mod_cast hn
    field_simp [hn'.ne',show (n:ℝ)-1≠0 by linarith]
    ring

end
end TreeInference.Assignment
