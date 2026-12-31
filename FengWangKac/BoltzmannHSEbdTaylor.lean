import FengWangKac.BoltzmannHSEbdProbe

/-! # Using pair energy cancellation to gain a second relative speed factor -/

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

theorem clip_pair {a' c' : ℝ} (he : a'+c' = a+c) (ha : |a-c| ≤ M)
    (hc : |a'-a| ≤ M) (hd : |a'-a| ≤ M*θ) :
    (clip a')^2 - (clip a)^2 + ((clip c')^2 - (clip c)^2) ≤ 4*M^2*θ := by
  have h₁ := clip_taylor a a'
  have h₂ := clip_taylor c c'
  rw [show c'-c = -(a'-a) by linarith] at h₂
  have h₃ : (clip c - clip a) * (a'-a) ≤ M*(M*θ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm (clip c)]
    exact mul_le_mul ((clip_lip _ _).trans ha) hd (abs_nonneg _)
      ((abs_nonneg _).trans ha)
  have h₄ := mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← sq, sq_abs] at h₄
  linarith

def squared (r : ℝ) (v : Velocity) := (‖v‖/r)^2

theorem squared_diff (hr : 0 < r) (hv : ‖v‖ ≤ 2*L*r) (hw : ‖w‖ ≤ 2*L*r)
    (he : ‖v-w‖ ≤ d) :
    |squared r v - squared r w| ≤ 4*L*d/r := by
  have hl : 0 ≤ L := nonneg_of_mul_nonneg_left (show 0 ≤ L*r by
    linarith [norm_nonneg v]) hr
  have h₁ := (abs_norm_sub_norm_le v w).trans he
  have hd := (norm_nonneg _).trans he
  rw [squared,squared,div_pow,div_pow,← sub_div,sq_sub_sq,abs_div,abs_of_pos (by positivity :
    0 < r^2),abs_mul]
  have h₂ : |‖v‖ + ‖w‖| ≤ 4*L*r := by rw [abs_of_nonneg (by positivity)]; linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ r^2)).trans_eq ?_
  field_simp

theorem pair_square (hr : 0 < r) (hv : ‖p.1-x‖ ≤ L*r) (hw : ‖p.2-x‖ ≤ L*r)
    (σ : Direction) :
    move (smooth r) x p σ + move (smooth r) x p.swap (-σ) ≤
      4*(4*L*speed p/r)^2*bend (incoming p) σ := by
  have he := shifted_energy p σ x
  have hh : 0 ≤ L*r := (norm_nonneg _).trans hv
  have hv' : ‖(outgoing p σ).1-x‖ ≤ 2*L*r := by
    nlinarith only [hh,he,sq_nonneg ‖(outgoing p σ).2-x‖,
      pow_le_pow_left₀ (norm_nonneg _) hv 2,pow_le_pow_left₀ (norm_nonneg _) hw 2]
  have hz (d : ℝ) (hd : ‖shift p σ‖ ≤ d) :
      |squared r ((outgoing p σ).1-x) - squared r (p.1-x)| ≤ 4*L*d/r := by
    refine squared_diff hr hv' (by linarith) ?_
    simpa only [outgoing_shift,sub_sub_sub_cancel_right,add_sub_cancel_left] using hd
  simp only [move,gain,outgoing_swap,Prod.fst_swap,smooth,profile]
  refine clip_pair ?_ ?_ (hz _ (shift_le_speed p σ)) ?_
  · simp only [div_pow,← add_div,he]
  · refine squared_diff hr (by linarith) (by linarith) ?_
    rw [sub_sub_sub_cancel_right]
    exact le_rfl
  have hb := bend_nn (incoming p) σ
  refine le_trans (hz _ ((bend_shift p σ).trans (mul_le_mul_of_nonneg_right
    (half_le_self (speed_nonneg p)) hb))) ?_
  exact le_of_eq (by ring)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
