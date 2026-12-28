import FengWangKac.BoltzmannAppendixCoefficients

/-! # Summing controlled jets and commuting spatial derivatives with the series -/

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

variable {A₀ : ℕ → ℝ}

theorem cap_summable (hs : Summable A₀) (hf : ∀ i, Cap (seq i) (A₀ i) R) (v : Velocity) :
    Summable fun i => seq i v :=
  .of_norm_bounded hs (fun i => (Real.norm_eq_abs _).trans_le ((hf i).sup.bound v))

theorem cap_tsum (hs : Summable A₀) (hf : ∀ i, Cap (seq i) (A₀ i) R) :
    Cap (fun v => ∑' i, seq i v) (∑' i, A₀ i) R := by
  refine ⟨continuous_tsum (fun i => (hf i).continuous) hs
    (fun i v => (Real.norm_eq_abs _).trans_le ((hf i).sup.bound v)),
    tsum_nonneg (fun i => (hf i).nonneg),(hf 0).radius,fun v => ?_⟩
  have hi := cap_summable hs hf v
  rw [← Real.norm_eq_abs,← hs.tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hi.norm).trans
    (hi.norm.tsum_le_tsum (fun i => (Real.norm_eq_abs _).trans_le ((hf i).le v))
      (hs.mul_right _))

theorem derivative_tsum (hs : Summable A₀) (hf : ∀ i, Guard (n+1) (seq i) (A₀ i) L R)
    (v : Velocity) :
    Summable (fun i => fderiv ℝ (seq i) v) ∧
    HasFDerivAt (fun w => ∑' i, seq i w) (∑' i, fderiv ℝ (seq i) v) v := by
  have hu := (hs.mul_right L).mul_left 3
  have hb (i : ℕ) (w : Velocity) : ‖fderiv ℝ (seq i) w‖ ≤ 3*(A₀ i * L) :=
    first_basis_bound (fun j => ((hf i).direction j).cap.sup.bound w)
  exact ⟨.of_norm_bounded hu (fun i => hb i v),
    hasFDerivAt_tsum (f := seq) (f' := fun i => fderiv ℝ (seq i)) hu
      (fun i w => ((hf i).diff w).hasFDerivAt) hb
      (cap_summable hs (fun i => (hf i).cap) v) v⟩

theorem direction_tsum (hs : Summable A₀) (hf : ∀ i, Guard (n+1) (seq i) (A₀ i) L R)
    (z : Velocity) :
    D z (fun v => ∑' i, seq i v) = fun v => ∑' i, D z (seq i) v := by
  funext v
  obtain ⟨hi,hd⟩ := derivative_tsum hs hf v
  rw [D,hd.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℝ z).map_tsum hi

theorem guard_tsum (hs : Summable A₀) (hf : ∀ i, Guard n (seq i) (A₀ i) L R) :
    Guard n (fun v => ∑' i, seq i v) (∑' i, A₀ i) L R := by
  induction n generalizing seq A₀ with
  | zero => exact cap_tsum hs (fun i => (hf i).cap)
  | succ n ih =>
    refine ⟨cap_tsum hs (fun i => (hf i).cap),
      fun v => (derivative_tsum hs hf v).2.differentiableAt,fun j => ?_⟩
    rw [direction_tsum hs hf,← hs.tsum_mul_right]
    exact ih (hs.mul_right L) (fun i => (hf i).direction j)

end Regularized
end Appendix

end FengWangKac.Boltzmann
