import FengWangKac.BoltzmannScorePowerGeometry

/-! # Four transverse directions in the spin representation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}

def projection (e d : Direction) (J : Spin) :=
  ⟪(e:Velocity), J.1 • frameMap J.2 (d:Velocity)⟫_ℝ

theorem tangents (d : Direction) (hd : dot d pole = 0) :
    ∃ T : Spin → Spin, MeasurePreserving T (spinLaw 0) (spinLaw 0) ∧
      (∀ v J, partner v (T J) = partner v J) ∧
      (∀ (e : Direction) J, ⟪(e:Velocity),spinTangent (T J)⟫_ℝ = projection e d J) := by
  have he : ⟪circle 0,circle (π/2)⟫_ℝ = 0 := by simpa using circle_orthogonal 0
  obtain ⟨V,hV,hW⟩ := pair_frame (x := circle 0) (u := circle 0)
    (y := circle (π/2)) (v := (d:Velocity)) rfl (by simp)
    (by rw [he,circle_zero,real_inner_comm]; exact hd.symm)
  refine ⟨fun z => (z.1,z.2*V),
    (MeasurePreserving.id (radialLaw 0)).prod (measurePreserving_mul_right uniformFrame V),?_,?_⟩
  · intro v J
    simp only [partner,spoke,frame_mul,hV]
  intro e J
  simp only [spinTangent,spoke,frame_mul,hW,projection]

theorem square_sum (e e' σ : Direction)
    (h : ∀ τ, dot pole τ^2 + dot e' τ^2 + dot σ τ^2 = 1) (J : Spin) :
    ⟪(e:Velocity),spoke J 0⟫_ℝ^2 + projection e e' J ^ 2 + projection e σ J ^ 2 = ‖spoke J 0‖^2 := by
  obtain ⟨τ,hτ⟩ := (turn (frameMap J.2)).surjective e
  have hm (d : Direction) : projection e d J = J.1 * dot d τ := by
    have hh : frameMap J.2 (τ : Velocity) = (e:Velocity) := congrArg Subtype.val hτ
    rw [projection,real_inner_smul_right,real_inner_comm,← hh,LinearIsometryEquiv.inner_map_map]
    rfl
  rw [spoke_norm,sq_abs,show ⟪(e:Velocity),spoke J 0⟫_ℝ = projection e pole J by
    rw [spoke,circle_zero]; rfl,hm,hm,hm]
  linarith only [congrArg (fun y : ℝ => J.1^2 * y) (h τ)]

theorem choose_axis (e e' σ : Direction)
    (h : ∀ τ, dot pole τ^2 + dot e' τ^2 + dot σ τ^2 = 1)
    (he : ⟪(e : Velocity),spoke J 0⟫_ℝ^2 + 4 ≤ ‖spoke J 0‖^2) :
    1 ≤ |projection e e' J| ∨ 1 ≤ |projection e σ J| := by
  by_contra! hh
  nlinarith only [he,square_sum e e' σ h J,
    pow_le_pow_left₀ (abs_nonneg _) hh.1.le 2,pow_le_pow_left₀ (abs_nonneg _) hh.2.le 2,
    sq_abs (projection e e' J),sq_abs (projection e σ J)]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
