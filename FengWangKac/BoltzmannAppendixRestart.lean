import FengWangKac.BoltzmannAppendixLocalJet

/-! # Restarting with a smaller amplitude by increasing only the auxiliary bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem Cap.enlarge (hf : Cap f K R) (hr : R ≤ R₀) : Cap f K R₀ :=
  ⟨hf.continuous,hf.nonneg,hf.radius.trans hr,fun v => (hf.le v).trans
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right hr (tail_pos _ _).le)) hf.nonneg)⟩

theorem Guard.enlarge (hf : Guard n f K L R) (hl : 0 ≤ L) (hk : K ≤ K')
    (hl' : L ≤ L') (hr : R ≤ R₀) : Guard n f K' L' R₀ := by
  induction n generalizing f K K' with
  | zero => exact (hf.cap.mono hk).enlarge hr
  | succ n ih =>
    exact ⟨(hf.cap.mono hk).enlarge hr,hf.diff,
      fun i => ih (hf.direction i) (mul_le_mul hk hl' hl (hf.cap.nonneg.trans hk))⟩

theorem Cap.mk_of_bounds (hc : Continuous f) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hs : ∀ v, |f v| ≤ K) (hd : ∀ v, |f v| ≤ K*R*tail 8 v) : Cap f K R := by
  refine ⟨hc,hk,hr,fun v => ?_⟩
  rw [shield,mul_min_of_nonneg _ _ hk,mul_one,← mul_assoc]
  exact le_min (hs v) (hd v)

theorem Cap.tail_bound (hf : Cap f K R) (v : Velocity) : |f v| ≤ K*R*tail 8 v :=
  (hf.le v).trans ((mul_le_mul_of_nonneg_left (shield_tail _ _) hf.nonneg).trans_eq
    (mul_assoc _ _ _).symm)

theorem Guard.restart (hf : Guard (n+1) f K L R) (hl : 1 ≤ L)
    (hk : 0 < K') (hs : ∀ v, |f v| ≤ K') :
    ∃ L' R₀, L ≤ L' ∧ R ≤ R₀ ∧ Guard (n+1) f K' L' R₀ := by
  let L' := max L (K*L/K')
  let R₀ := max R (K*R/K')
  have hm : L ≤ L' := le_max_left _ _
  have hr : R ≤ R₀ := le_max_left _ _
  have hd : K*L ≤ K'*L' := (div_le_iff₀' hk).mp (le_max_right _ _)
  have ht : K*R ≤ K'*R₀ := (div_le_iff₀' hk).mp (le_max_right _ _)
  refine ⟨L',R₀,hm,hr,?_,hf.diff,fun i => (hf.direction i).enlarge
    (zero_le_one.trans hl) hd hm hr⟩
  exact Cap.mk_of_bounds hf.cap.continuous hk.le (hf.cap.radius.trans hr) hs
    (fun v => (hf.cap.tail_bound v).trans (mul_le_mul_of_nonneg_right ht (tail_pos _ _).le))

theorem Segment.radius (h : Segment ρ γ a u T K L R) : 0 ≤ R :=
  (h.guard 0 ⟨le_rfl,h.time⟩).cap.radius

theorem Segment.enlarge (h : Segment ρ γ a u T K L R)
    (hk : K ≤ K') (hl : L ≤ L') (hr : R ≤ R₀) : Segment ρ γ a u T K' L' R₀ :=
  ⟨h.time,h.amplitude.trans_le hk,h.scale.trans hl,
    fun t ht => (h.guard t ht).enlarge (zero_le_one.trans h.scale) hk hl hr,h.equation⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
