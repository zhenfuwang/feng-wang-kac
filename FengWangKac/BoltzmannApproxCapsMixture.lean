import FengWangKac.BoltzmannApproxCapsDrift
import FengWangKac.BoltzmannHSLpAdd
import FengWangKac.BoltzmannCapMassFlux

/-! # Affine decomposition of the tested collision operator -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

open Comparison

theorem slice_test (hs : LogSlice f c C a A L) (hb : Appendix.ClassicalUpgrade.FirstMoment b)
    (hγ : VerySoft γ) (hr : 0 < r) (x : Velocity) :
    Integrable (CapMass.test f x r) (full b γ).law := by
  have hf := Density.of_slice hs
  have hh := inverse_of_slice hs (le_refl _)
  have hI : 0 ≤ Fisher.information f :=
    (integral_nonneg (fun v => mul_nonneg (inverse_nn (v-0)) (hf.nonneg v))).trans
      (hh 0).le
  have hd := displacement_bound hf hγ hh hI hb
  have hm : Measurable (CapMass.test f x r) :=
    ((product_measurable hf).comp measurable_fst).mul (move_meas (CapMass.probe_cap hr) x)
  refine (hd.integrable.const_mul (2/r)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun e => ?_)
  have h₀ : 0 ≤ product f f e.1 := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  rw [CapMass.test,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
  have he := (CapMass.probe_cap hr).lip ((after e).1-x) ((before e).1-x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at he
  exact (mul_le_mul_of_nonneg_left he h₀).trans_eq (by unfold displacement before; ring)

/-- The law of any approximant is an affine combination of two fixed laws.
For large indices the original law retains at least half the weight. -/
def share (S : Scheme b γ f) (i : ℕ) := S.coefficient i / S.coefficient 0

theorem shares (S : Scheme b γ f) :
    ∀ᶠ i in atTop, share S i ∈ Ioc (0:ℝ) (1/2) := by
  have he : Tendsto (share S) atTop (𝓝 0) := by
    simpa only [zero_div,share] using S.small.div_const (S.coefficient 0)
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  exact ⟨div_pos (S.range i).1 (S.range 0).1,hi⟩

theorem mixed_motion (S : Scheme b γ f) (i : ℕ) (hs : LogSlice g c C a A L)
    (hγ : VerySoft γ') (hr : 0 < r) (x : Velocity) :
    CapMass.motion (S.law i) γ' g x r = (1-share S i) * CapMass.motion b γ' g x r +
      share S i * CapMass.motion (S.law 0) γ' g x r := by
  have h₁ : Integrable (fun e => full b γ' e * CapMass.test g x r e) events :=
    (full b γ').pair.law_integrable.mp (slice_test hs S.base hγ hr x)
  have h₂ : Integrable (fun e => full (S.law 0) γ' e * CapMass.test g x r e) events :=
    (full (S.law 0) γ').pair.law_integrable.mp
    (slice_test hs (S.first_law 0) hγ hr x)
  have he (B : Angular) : CapMass.motion B γ' g x r =
      ∫ e, full B γ' e * CapMass.test g x r e ∂events := (full B γ').pair.law_integral _
  rw [he,he,he,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  rintro ⟨p,σ⟩
  dsimp only
  rw [(S.adds i).rate_eq,(S.adds 0).rate_eq,share]
  have h₀ := (S.range 0).1
  field_simp
  ring

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
