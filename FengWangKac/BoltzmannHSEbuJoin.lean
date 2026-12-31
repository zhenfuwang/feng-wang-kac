import FengWangKac.BoltzmannHSEbuMove

/-! # Integration of localized and remote error envelopes in separate orders -/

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
theorem integrated {j : Pair → ℝ} (hj : Expected volume j C) :
    Expected volume (fun w => ∫ v, j (v,w)) C := by
  refine ⟨hj.integrable.integral_prod_right,?_⟩
  exact (integral_prod_symm j hj.integrable).symm.trans_le hj.le

theorem by_fibers {F : Pair → ℝ} {J : Velocity → ℝ} {H : Pair → ℝ}
    (hm : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hj : Expected volume J C) (hh : Expected volume H D)
    (he : ∀ᵐ w ∂volume, ∃ Y : Velocity → ℝ,
      Expected volume Y (J w) ∧ ∀ᵐ v ∂volume, F (v,w) ≤ Y v + H (v,w)) :
    Expected volume F (C+D) := by
  have ht := hj.add (integrated hh)
  apply Fisher.Temporal.reverse (P := fun p => F p.swap)
  refine Fisher.Temporal.joint (hm.comp measurable_swap) (fun p => hn p.swap) ht ?_
  filter_upwards [he,hh.integrable.prod_left_ae] with w hw hw'
  obtain ⟨Y,hy,hu⟩ := hw
  have h₀ : Expected volume (fun v => H (v,w)) (∫ v, H (v,w)) := ⟨hw',le_rfl⟩
  exact (hy.add h₀).mono_ae (hm.comp (measurable_id.prodMk (measurable_const (a := w))))
    (ae_of_all _ (fun v => hn (v,w))) hu

theorem switch_or_zero (hs : Separation K A L r)
    (hh : ‖h‖ ≤ r) (x w : Velocity) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :
    Switch K A L r ‖x-w‖ ‖x-(w+h)‖ ∨
      ∀ v, residual b L A r γ f x h (v,w) = 0 := by
  by_cases hz : L*r < ‖x-w‖ ∨ L*r < ‖x-(w+h)‖
  · refine Or.inl ⟨hs,hz,(abs_norm_sub_norm_le _ _).trans ?_⟩
    rw [show x-w-(x-(w+h))=h by abel]
    exact hh
  right
  intro v
  push Not at hz
  rw [residual]
  dsimp only
  rw [pulse_zero hz.1,pulse_zero hz.2,mul_zero,mul_zero,sub_zero]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
