import FengWangKac.BoltzmannFisherTangent

/-! # The Fisher information inequality for densities with locally Lipschitz scores -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem inequality (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) ≤ ((4*L)^2+6*(4*L)) * defect b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := (information_limit hF hf').sub (information_limit hG hg')
  have he := defect_limit hF hG hf' hg' hb.folded hγ r
  exact le_of_tendsto_of_tendsto' (hi.const_mul r) (he.const_mul _)
    (fun n => tangent (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hs hd hr)

end Approximation
end Fisher

end FengWangKac.Boltzmann
