import FengWangKac.BoltzmannAppendixGaussianTaylor

/-! # Upper contact inequality for the two reflected displacements -/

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

def Highest (s : ℝ) (f : Velocity → ℝ) (v : Velocity) : Prop :=
  ∀ y, profile s f y ≤ profile s f v

theorem Highest.shift (hh : Highest s f v) (hn : ∀ w, 0 ≤ f w) (x : Spin)
    (z : Velocity) (he : ⟪spoke x 0,z⟫_ℝ = 0) :
    f (v+z)*f (partner v x) ≤
      f v * gauss s (partner v x+z) * profile s f (partner v x) := by
  have hl : f (v+z) ≤ profile s f v * gauss s (v+z) := by
    exact (profile_equation s f (v+z)).symm.trans_le
      ((mul_le_mul_of_nonneg_left (hh _) (gauss_pos _ _).le).trans_eq (mul_comm _ _))
  refine (mul_le_mul_of_nonneg_right hl (hn _)).trans_eq ?_
  rw [mul_assoc,gauss_transfer s v z x he,← mul_assoc,mul_comm (profile _ _ v),
    show gauss s v * profile s f v = f v from profile_equation _ _ _,mul_assoc]

theorem Highest.reflected (hh : Highest s f v) (hs : 0 ≤ s) (hn : ∀ w, 0 ≤ f w)
    (ht : FoldAngle θ) (x : Spin) :
    Decay.reflected f v θ x ≤ 48*s*f v*sin θ^2 *
      (spinWeight x * profile s f (partner v x)) := by
  have hp := hh.shift hn x _ (recoil_perp θ x)
  have hm := hh.shift hn x (-recoil θ x) (by rw [inner_neg_right,recoil_perp,neg_zero])
  rw [← sub_eq_add_neg,← sub_eq_add_neg] at hm
  have h₁ : 0 ≤ profile s f (partner v x) := mul_nonneg (exp_pos _).le (hn _)
  have h₂ := (gauss_symmetric hs (partner v x) (recoil θ x)).trans
    (mul_le_mul_of_nonneg_left (recoil_sq ht x) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hn v) h₁)
  have h₄ := congrArg (fun a => f v * a)
    (show gauss s (partner v x) * profile s f (partner v x) = f (partner v x) from
      profile_equation _ _ _)
  dsimp only at h₄
  have he : recoil (-θ) x = -recoil θ x := by
    rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
  rw [Decay.reflected,moved,moved,Decay.incomingMass,he,← sub_eq_add_neg]
  linarith only [hp,hm,h₃,h₄]

end Regularized
end Appendix

end FengWangKac.Boltzmann
