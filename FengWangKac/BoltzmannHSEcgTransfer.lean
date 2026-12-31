import FengWangKac.BoltzmannHSEcgArc

/-! # Passing the fixed-velocity partner variation estimate to viscosity limits -/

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

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem turn_compare (hf : Density f) (hg : Density g) (hs : FoldAngle s)
    (hb : Expected (spinLaw 0) (turn f v s) B) :
    Expected (spinLaw 0) (turn g v s) (B+9*velocityL1 f g) := by
  have hm := (hf.measurable.sub hg.measurable).abs
  have hi : Expected volume (fun w => |f w-g w|) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have h₁ := mate_value hs hi hm (integral_nonneg fun _ => abs_nonneg _) v
  have h₂ := partner_value hi hm v
  refine ((hb.add (h₁.add h₂)).mono (turn_meas hg.measurable v s)
    (turn_nonneg g v s) (fun J => ?_)).trans (le_of_eq (by ring))
  unfold turn
  have hp : 1 ≤ 1+|J.1| := le_add_of_nonneg_right (abs_nonneg _)
  have hh := add_nonneg (abs_nonneg (f (mate v s J)-g (mate v s J)))
    (abs_nonneg (f (partner v J)-g (partner v J)))
  refine le_trans ?_ (add_le_add le_rfl (div_le_self hh hp))
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hp)
  linarith only [abs_sub_le (g (mate v s J)) (f (mate v s J)) (g (partner v J)),
    abs_sub_le (f (mate v s J)) (f (partner v J)) (g (partner v J)),
    abs_sub_comm (f (mate v s J)) (g (mate v s J))]

def Turns (f : Velocity → ℝ) (K : ℝ) :=
  ∀ v, ∀ s, FoldAngle s → Expected (spinLaw 0) (turn f v s) (K*s)

theorem limit_turn (hl : S.Limit φ u) (ht : 0 ≤ t) (hg : Density g)
    (he : g =ᵐ[volume] u t) : Turns g (8*(1+Fisher.information f)) := by
  intro v s hs
  have hh (n : ℕ) : Expected (spinLaw 0) (turn g v s)
      (8*(1+Fisher.information f)*s+9*velocityL1 (S.path (φ n) t) (u t)) := by
    obtain ⟨_,_,_,_,_,hd⟩ := S.slice (φ n) ht
    have he' : velocityL1 (S.path (φ n) t) (u t) = velocityL1 (S.path (φ n) t) g :=
      integral_congr_ae (he.mono fun _ hw => by simp only [hw])
    rw [he']
    exact turn_compare (S.densities (φ n) ht) hg hs
      (turn_expected hd (S.information _ ht) v hs)
  have h := ((hl.strong t ht).const_mul 9).const_add (8*(1+Fisher.information f)*s)
  rw [mul_zero,add_zero] at h
  exact ⟨(hh 0).integrable,ge_of_tendsto' h fun n => (hh n).le⟩

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
