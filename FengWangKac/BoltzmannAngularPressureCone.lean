import FengWangKac.BoltzmannAngularPressureAverage

/-! # The angular integral over partners close to an unoriented line -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

def cone (x : Velocity) (e : Direction) (θ : ℝ) :=
  {w : Velocity | Transverse.sine e (incoming (x,w)) ≤ θ}

theorem sine_meas (x : Velocity) (e : Direction) :
    Measurable (fun w => Transverse.sine e (incoming (x,w))) := by
  have hi : Measurable (fun w => (incoming (x,w):Velocity)) :=
    measurable_subtype_coe.comp (measurable_incoming.comp (measurable_const.prodMk measurable_id))
  exact (Continuous.measurable (show Continuous (fun v => ‖Transverse.side e v‖)
    by unfold Transverse.side; fun_prop)).comp hi

theorem cone_meas (x : Velocity) (e : Direction) (θ : ℝ) :
    MeasurableSet (cone x e θ) := measurableSet_le (sine_meas _ _) measurable_const

def weighted (g : Velocity → ℝ) (x : Velocity) (e : Direction) (θ : ℝ) (w : Velocity) :=
  g w * Transverse.inverse x e θ w

theorem coarse (hm : Measurable g) (hi : Integrable g) (hn : ∀ w, 0 ≤ g w)
    (hθ : 0 < θ) (x : Velocity) (e : Direction) :
    Expected volume (weighted g x e θ) (θ⁻¹ * ∫ w, g w) := by
  have hg : Expected volume g (∫ w, g w) := ⟨hi,le_rfl⟩
  refine (hg.scale (inv_nonneg.mpr hθ.le)).mono
    (hm.mul (measurable_const.max (sine_meas x e)).inv)
    (fun _ => mul_nonneg (hn _) (by unfold Transverse.inverse; positivity)) ?_
  intro w
  rw [weighted,mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hθ (le_max_left _ _)) (hn w)

theorem step (hm : Measurable g) (hi : Integrable g) (hn : ∀ w, 0 ≤ g w)
    (hr : 0 < r) (x : Velocity) (e : Direction) :
    (∫ w, weighted g x e r w) ≤ (∫ w, weighted g x e (2*r) w) +
      r⁻¹ * (∫ w in cone x e (2*r), g w) := by
  have h₁ := (hi.indicator (cone_meas x e (2*r))).const_mul r⁻¹
  have h₂ := (coarse hm hi hn (by positivity : 0 < 2*r) x e).integrable
  refine le_trans (integral_mono (coarse hm hi hn hr x e).integrable (h₂.add h₁) ?_) ?_
  · intro w
    simp only [Pi.add_apply,weighted,Transverse.inverse]
    by_cases hw : w ∈ cone x e (2*r)
    · rw [indicator_of_mem hw,mul_comm r⁻¹]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ hr (le_max_left _ _)) (hn w)).trans
        (le_add_of_nonneg_left (mul_nonneg (hn w) (by positivity)))
    have hh : 2*r < Transverse.sine e (incoming (x,w)) := lt_of_not_ge hw
    rw [indicator_of_notMem hw,mul_zero,add_zero,max_eq_right hh.le,
      max_eq_right (show r ≤ Transverse.sine e (incoming (x,w)) by linarith)]
  simp only [Pi.add_apply]
  rw [integral_add h₂ h₁,integral_const_mul,integral_indicator (cone_meas x e _)]

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
