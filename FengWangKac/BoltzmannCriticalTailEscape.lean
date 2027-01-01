import FengWangKac.BoltzmannCriticalTailReserve

/-! # Paying only for high density excess at large velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

/-- The joint velocity and height tail, including equality at the velocity cutoff. -/
def outer (M : ℝ) (f : Velocity → ℝ) (U : ℝ) :=
  {v | U ≤ bracket v}.indicator (Superlevel.excess M f)

theorem Ready.escape (h : Ready f γ R) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (v : Velocity)
    (hi : Integrable (fun x => Superlevel.sample M f s (x,v)) (spinLaw γ)) :
    Superlevel.excess M f v ≤
      2 * retention R U * (∫ x, Superlevel.sample M f s (x,v) ∂spinLaw γ) +
        outer M f U v := by
  have ha := retention_pos h.radius hU
  rcases lt_or_ge (bracket v) U with hv|hv
  · refine le_add_of_le_of_nonneg ?_ (indicator_nonneg (fun w _ => excess_nn _ _ _) v)
    rw [integral_congr_ae (sample_eq γ M f v s),integral_const_mul]
    by_cases hz : Superlevel.excess M f v = 0
    · simp [hz]
    have hj : Integrable (knocked M f v s) (spinLaw γ) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hz) _).mp
        (hi.congr (sample_eq γ M f v s))
    linarith only [mul_le_mul_of_nonneg_left
      (h.exit hM hs hr hu ht hU hv.le hj) (excess_nn M f v)]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (integral_nonneg fun _ => leak_nn h.density M _)) ?_
  exact (indicator_of_mem (show v ∈ {v | U ≤ bracket v} from hv) _).symm.le

theorem Ready.dispersion (h : Ready f γ R) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (outer M f U) B)
    (hi : Integrable (Superlevel.sample M f s) ((spinLaw γ).prod volume)) :
    tail M f ≤ 2 * retention R U * dispersed γ M f s + B := by
  have hx : Expected volume (fun v => ∫ x, Superlevel.sample M f s (x,v) ∂spinLaw γ)
      (dispersed γ M f s) :=
    ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.le⟩
  have hy := retention_pos h.radius hU
  have hh := (hx.scale (by positivity : 0 ≤ 2*retention R U)).add hw
  exact (integral_mono_ae (excess_int h.density hM.le) hh.integrable
    (hi.prod_left_ae.mono fun v hv => h.escape hM hs hr hu ht hU v hv)).trans hh.le

theorem of_control (h : Control f γ R K) : Ready f γ R :=
  ⟨h.density,h.soft,h.radius,h.moments⟩

theorem escape (h : Control f γ R K) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (v : Velocity) :
    Superlevel.excess M f v ≤
      2 * retention R U * (∫ x, Superlevel.sample M f s (x,v) ∂spinLaw γ) +
        outer M f U v := by
  exact (of_control h).escape hM hs hr hu ht hU v
    (((h.integrable M v s).const_mul _).congr (sample_eq γ M f v s).symm)

theorem dispersion (h : Control f γ R K) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (outer M f U) B)
    (hi : Integrable (Superlevel.sample M f s) ((spinLaw γ).prod volume)) :
    tail M f ≤ 2 * retention R U * dispersed γ M f s + B := by
  exact (of_control h).dispersion hM hs hr hu ht hU hw hi

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
