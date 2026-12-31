import FengWangKac.BoltzmannHSEbpGate

/-! # Angular expectation of the discrepancy between translated masks -/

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
namespace Switch
variable (hs : Switch K A L r d d₀)
include hs

theorem delta_radial (hh : d ≤ L*r ∨ d₀ ≤ L*r) (b : Angular) (e σ : Direction) :
    changeMask b L A r d d₀ e σ ≤
      (L+1)*(r/d)*wide b e (threshold A r d) σ := by
  have hd : d ≤ (L+1)*r := by
    rcases hh with h|h
    · linarith [hs.positive]
    linarith [hs.left]
  have hz : 1 ≤ (L+1)*(r/d) := by rw [← mul_div_assoc,le_div_iff₀ hs.pos,one_mul]; exact hd
  refine le_trans ?_ (le_mul_of_one_le_left (wide_nn _ _ _ _) hz)
  rw [changeMask,abs_le]
  constructor
  · linarith only [opened_nn b L A r d e σ,
      opened_major (hs.threshold_low.trans hs.other.1) b L e σ]
  linarith only [opened_nn b L A r d₀ e σ,
    opened_major (hs.threshold_low.trans hs.main.1) b L e σ]

theorem delta_expected (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (e : Direction) :
    Expected surface (changeMask b L A r d d₀ e)
      ((8*D+(L+1)*G)*(r/d)*(threshold A r d)^(-ν₀)) := by
  have hr := hs.positive
  have hd := hs.pos
  have hL := hs.long
  have hi := window_expected hb hg hs.threshold_pos hs.threshold_low hs.ordered
    hs.angle_high hs.width e
  have hj := (hg.long e hs.threshold_pos).scale
    (show 0 ≤ (L+1)*(r/d) by positivity)
  refine ((hi.add hj).mono (changeMask_meas _ _ _ _ _ _ _)
    (fun _ => abs_nonneg _) ?_).trans (le_of_eq (by ring))
  intro σ
  by_cases hh : L*r < d ∧ L*r < d₀
  · exact (hs.delta_angle hh.1 hh.2 b e σ).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (wide_nn _ _ _ _)))
  have hh' : d ≤ L*r ∨ d₀ ≤ L*r := by
    exact or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun h => hh ⟨lt_of_not_ge hn,h⟩
  exact (hs.delta_radial hh' _ _ _).trans (le_add_of_nonneg_left (window_mem _ _ _ _ _).1)

theorem zero_discrepancy (hd : 1/16 ≤ d) (ht : 1/8 ≤ d * bend e σ) (b : Angular) :
    opened b L A r d e σ = b (dot e σ) ∧ opened b L A r d₀ e σ = b (dot e σ) := by
  have h₀ : L*r ≤ 1/32 := by linarith [hs.small,hs.unit]
  have h₁ : A*r ≤ 1/16 := by linarith [hs.frozen,hs.unit]
  have h₂ : r ≤ 1/64 := by linarith [mul_le_mul_of_nonneg_right hs.distant hs.positive.le,
    hs.positive]
  have h₃ : d/2 ≤ d₀ := by linarith [hs.left]
  have h₄ : A*r < d₀ * bend e σ := by
    have hh : A*r < 1/16 := by
      linarith [mul_le_mul_of_nonneg_right hs.gap hs.positive.le]
    linarith [mul_le_mul_of_nonneg_right h₃ (bend_nn e σ)]
  rw [opened,opened,if_pos (by linarith : L*r < d),if_pos (by linarith [hs.left] : L*r < d₀),
    wide,wide,if_pos ((div_lt_iff₀' hs.pos).mpr (by linarith)),
    if_pos ((div_lt_iff₀' hs.pos').mpr h₄)]
  exact ⟨rfl,rfl⟩

end Switch

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
