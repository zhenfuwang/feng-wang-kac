import FengWangKac.BoltzmannHSEbqEvent

/-! # Complementary-sector response at a freely chosen partner distance -/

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
def pulse (b : Angular) (L A r d γ : ℝ) (ψ : Velocity → ℝ) (x v w : Velocity) :=
  ∫ σ, opened b L A r d (incoming (v,w)) σ * swing γ ψ x (v,w) σ ∂surface

theorem pulse_eq (hd : L*r < d) (b : Angular) (A γ : ℝ) (ψ : Velocity → ℝ)
    (x v w : Velocity) :
    pulse b L A r d γ ψ x v w = portion (major b (A*r/d)) γ ψ x (v,w) := by
  simp only [pulse,opened,if_pos hd,portion,major]

theorem pulse_zero (hd : d ≤ L*r) (b : Angular) (A γ : ℝ) (ψ : Velocity → ℝ)
    (x v w : Velocity) : pulse b L A r d γ ψ x v w = 0 := by
  simp [pulse,opened,not_lt.mpr hd]

theorem pulse_int (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (L A d γ : ℝ) (x v w : Velocity) :
    Integrable (fun σ => opened b L A r d (incoming (v,w)) σ *
      swing γ ψ x (v,w) σ) surface := by
  by_cases hd : L*r < d
  · simp only [opened,if_pos hd]
    exact (major_part _ _).int hb hp γ x (v,w)
  simp [opened,hd]

theorem pulse_turn {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (b : Angular) (L A r d γ : ℝ) (ψ : Velocity → ℝ) :
    pulse b L A r d γ ψ x v w =
      ∫ σ, opened b L A r d (incoming (x,w)) σ *
        swing γ ψ x (v,w) (turn U σ) ∂surface := by
  rw [pulse,← (turn_preserving U).integral_comp']
  simp only [opened,wide,bend,dot_turn U hU]

theorem pulse_turn_int {U : Orthogonal}
    (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hb : Charges b ν₀ G) (hp : Probe r ψ) (L A d γ : ℝ) :
    Integrable (fun σ => opened b L A r d (incoming (x,w)) σ *
      swing γ ψ x (v,w) (turn U σ)) surface := by
  have hh := ((turn_preserving U).integrable_comp_emb (turn U).measurableEmbedding).mpr
    (pulse_int hb hp L A d γ x v w)
  simpa only [Function.comp_def,opened,wide,bend,dot_turn U hU] using hh

theorem pulse_bound (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hi : Integrable (opened b L A r d (incoming (x,w))) surface) (v : Velocity) :
    |pulse b L A r d γ ψ x v w| ≤
      64*‖x-w‖^γ * channel r x w (opened b L A r d (incoming (x,w))) v := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  rw [pulse_turn hU]
  exact screen_channel hp hd hγ hU hV hi (fun _ => abs_of_nonneg (opened_nn _ _ _ _ _ _ _))
    (fun _ hh => (hb.folded _ (opened_ne hh).2.2).1) (pulse_turn_int hU hb hp L A d γ)

theorem pulse_change (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hi : Integrable (changeMask b L A r d d₀ (incoming (x,w))) surface) (v : Velocity) :
    |pulse b L A r d γ ψ x v w - pulse b L A r d₀ γ ψ x v w| ≤
      64*‖x-w‖^γ * channel r x w (changeMask b L A r d d₀ (incoming (x,w))) v := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  have h₁ := pulse_turn_int hU hb hp L A d γ
  have h₂ := pulse_turn_int hU hb hp L A d₀ γ
  rw [pulse_turn hU,pulse_turn hU,← integral_sub h₁ h₂]
  simp_rw [← sub_mul]
  refine screen_channel hp hd hγ hU hV hi (fun _ => rfl) ?_ ?_
  · intro σ hn
    apply (hb.folded _ ?_).1
    intro hz
    simp [opened,wide,hz] at hn
  simp_rw [sub_mul]
  exact h₁.sub h₂

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
