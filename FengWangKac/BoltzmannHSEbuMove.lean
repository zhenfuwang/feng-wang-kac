import FengWangKac.BoltzmannHSEbuMask

/-! # Exact simultaneous-translation identity for a signed masked probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem shifted_speed (v w h : Velocity) : speed (v+h,w+h) = speed (v,w) := by
  simp [speed,relative]

theorem shifted_axis (v w h : Velocity) : incoming (v+h,w+h) = incoming (v,w) := by
  by_cases hz : speed (v,w) = 0
  · simp [incoming,shifted_speed,hz]
  apply Subtype.ext
  rw [incoming_eq (by rw [shifted_speed]; exact hz),incoming_eq hz,shifted_speed]
  simp [relative]

theorem shifted_post (v w h : Velocity) (σ : Direction) :
    (outgoing (v+h,w+h) σ).1 = (outgoing (v,w) σ).1 + h := by
  rw [median_output,median_output,shifted_speed,shifted_axis]
  abel

theorem shifted_pulse (b : Angular) (L A r d γ : ℝ) (ψ : Velocity → ℝ)
    (x v w h : Velocity) :
    pulse b L A r d γ ψ (x+h) (v+h) (w+h) = pulse b L A r d γ ψ x v w := by
  simp only [pulse,swing,move,gain,shifted_axis,shifted_speed,shifted_post,
    add_sub_add_right_eq_sub]

theorem pulse_gap (hb : Charges b ν₀ G) (hr : 0 < r)
    (L A d γ : ℝ) (x v w h : Velocity) :
    pulse b L A r d γ (gap r h) x v w =
      pulse b L A r d γ (cone r) x v w - pulse b L A r d γ (cone r) (x+h) v w := by
  rw [pulse,pulse,pulse,← integral_sub
    (pulse_int hb (probe_cone hr) L A d γ x v w)
    (pulse_int hb (probe_cone hr) L A d γ (x+h) v w)]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [swing,move,gain,gap,sub_add_eq_sub_sub]
  ring

theorem masked_gap (hb : Charges b ν₀ G) (hr : 0 < r) (L A γ : ℝ)
    (f : Velocity → ℝ) (x h : Velocity) :
    masked b L A r γ (gap r h) f x x =
      masked b L A r γ (cone r) f x x - masked b L A r γ (cone r) f x (x+h) := by
  funext p
  rcases p with ⟨v,w⟩
  rw [Pi.sub_apply,masked_eq,masked_eq,masked_eq,pulse_gap hb hr,mul_sub]

theorem residual_eq (b : Angular) (L A r γ : ℝ)
    (f : Velocity → ℝ) (x h : Velocity) :
    residual b L A r γ f x h =
      masked b L A r γ (cone r) f x x -
        (fun p : Pair => masked b L A r γ (cone r) f x (x+h) (p+(h,h))) := by
  funext p
  rcases p with ⟨v,w⟩
  rw [Pi.sub_apply,show (v,w)+(h,h) = (v+h,w+h) from rfl,masked_eq,masked_eq,shifted_pulse]
  rfl

theorem residual_meas (hf : Density f) (hr : 0 < r)
    (b : Angular) (L A γ : ℝ) (x h : Velocity) :
    Measurable (residual b L A r γ f x h) := by
  rw [residual_eq]
  exact (masked_meas hf (probe_cone hr) b L A γ x x).sub
    ((masked_meas hf (probe_cone hr) b L A γ x (x+h)).comp (measurable_id.add_const (h,h)))

theorem shifted_identity (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hr : 0 < r) (L A : ℝ) (x h : Velocity) :
    (∫ p, masked b L A r γ (gap r h) f x x p) = ∫ p, residual b L A r γ f x h p := by
  have hi := masked_int hb hγ hf (probe_cone hr) L A x x
  have hj := masked_int hb hγ hf (probe_cone hr) L A x (x+h)
  simp only [masked_gap hb hr,residual_eq,Pi.sub_apply]
  have hm : MeasurePreserving (fun p : Pair => p+(h,h)) volume volume :=
    (measurePreserving_add_right volume h).prod (measurePreserving_add_right volume h)
  have he := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (masked b L A r γ (cone r) f x (x+h))
      (Measure.map (fun p : Pair => p+(h,h)) volume) by
        rw [hm.map_eq]; exact hj.aestronglyMeasurable)
  rw [hm.map_eq] at he
  rw [integral_sub hi hj,he]
  exact (integral_sub hi (hm.integrable_comp_of_integrable hj)).symm

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
