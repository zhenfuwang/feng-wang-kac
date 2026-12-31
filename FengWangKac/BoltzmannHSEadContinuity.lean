import FengWangKac.BoltzmannHSEadEnvelope

/-! # Continuity of normalized ball suprema in the density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

theorem integral_change (hf : Integrable f) (hg : Integrable g) (A : Set Velocity) :
    (∫ v in A, f v)-(∫ v in A, g v) ≤ velocityL1 f g := by
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  refine le_trans ?_ (setIntegral_le_integral (s := A) (hf.sub hg).abs
    (ae_of_all _ fun _ => abs_nonneg _))
  exact integral_mono (hf.sub hg).integrableOn (hf.sub hg).abs.integrableOn fun _ =>
    le_abs_self _

theorem difference (hm : 0 ≤ m) (hr : 0 < r) (α : ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    envelope m α r f - envelope m α r g ≤ r^(-α)*velocityL1 f g := by
  rw [sub_le_iff_le_add]
  refine sup_le hm fun x hx => le_trans ?_ (add_le_add le_rfl (at_le hg α hr hx))
  rw [← sub_le_iff_le_add,series,series,powerAt,powerAt,← mul_sub]
  exact mul_le_mul_of_nonneg_left (integral_change hf hg _) (by positivity)

theorem envelope_change (hm : 0 ≤ m) (hr : 0 < r) (α : ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    dist (envelope m α r f) (envelope m α r g) ≤ r^(-α)*velocityL1 f g := by
  rw [Real.dist_eq,abs_le']
  refine ⟨difference hm hr α hf hg,?_⟩
  rw [neg_sub,velocityL1_comm]
  exact difference hm hr α hg hf

theorem time_continuous (h : S.Limit φ u) (hm : 0 ≤ m) (hr : 0 < r) (α : ℝ) :
    ContinuousOn (fun t => envelope m α r (u t)) (Ici 0) := by
  have hK := S.modulus_pos
  let K := r^(-α)*S.modulus
  have hp : 0 ≤ K := by unfold K; positivity
  apply LipschitzOnWith.continuousOn (K := ⟨K,hp⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  refine (envelope_change hm hr α (h.density s hs).integrable (h.density t ht).integrable).trans ?_
  change _ ≤ K * dist s t
  rw [Real.dist_eq,show K = r^(-α)*S.modulus from rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.lipschitz hs ht) (by positivity)

theorem path_limit (h : S.Limit φ u) (hm : 0 ≤ m) (hr : 0 < r) (α : ℝ)
    (ht : 0 ≤ t) :
    Tendsto (fun n => envelope m α r (S.path (φ n) t)) atTop (𝓝 (envelope m α r (u t))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h₀ := (h.strong t ht).const_mul (r^(-α))
  rw [mul_zero] at h₀
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => envelope_change hm hr α
    (S.positive _ ht).integrable (h.density t ht).integrable) h₀

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
