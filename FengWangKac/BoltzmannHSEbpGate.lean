import FengWangKac.BoltzmannHSEbpSwitch

/-! # Sharp complementary-sector mask and a common denominator for translated angles -/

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
def opened (b : Angular) (L A r d : ℝ) (e σ : Direction) :=
  if L*r < d then wide b e (A*r/d) σ else 0

theorem opened_nn (b : Angular) (L A r d : ℝ) (e σ : Direction) :
    0 ≤ opened b L A r d e σ := by unfold opened; split; exact wide_nn _ _ _ _; exact le_rfl

theorem opened_le (b : Angular) (L A r d : ℝ) (e σ : Direction) :
    opened b L A r d e σ ≤ b (dot e σ) := by
  unfold opened
  split
  · exact wide_le _ _ _ _
  exact b.nonneg _

theorem opened_ne (h : opened b L A r d e σ ≠ 0) :
    L*r < d ∧ A*r/d < bend e σ ∧ b (dot e σ) ≠ 0 := by
  unfold opened at h
  split at h
  · exact ⟨by assumption,wide_of_ne h⟩
  contradiction

theorem opened_meas (b : Angular) (L A r d : ℝ) (e : Direction) :
    Measurable (opened b L A r d e) := by
  unfold opened
  by_cases h : L*r < d
  · simp only [if_pos h]
    exact wide_meas _ _ _
  simp only [if_neg h]
  exact measurable_const

theorem opened_major (h : s ≤ A*r/d) (b : Angular) (L : ℝ) (e σ : Direction) :
    opened b L A r d e σ ≤ wide b e s σ := by
  by_cases hz : opened b L A r d e σ = 0
  · rw [hz]; exact wide_nn _ _ _ _
  rw [wide,if_pos (h.trans_lt (opened_ne hz).2.1)]
  exact opened_le _ _ _ _ _ _ _

theorem opened_expected (hg : Charges b ν₀ G) (hs : 0 < s) (h : s ≤ A*r/d)
    (L : ℝ) (e : Direction) :
    Expected surface (opened b L A r d e) (G*s^(-ν₀)) :=
  (hg.long e hs).mono (opened_meas _ _ _ _ _ _) (opened_nn _ _ _ _ _ _)
    (opened_major h _ _ _)

def changeMask (b : Angular) (L A r d d₀ : ℝ) (e σ : Direction) :=
  |opened b L A r d e σ - opened b L A r d₀ e σ|

theorem changeMask_meas (b : Angular) (L A r d d₀ : ℝ) (e : Direction) :
    Measurable (changeMask b L A r d d₀ e) :=
  ((opened_meas _ _ _ _ _ _).sub (opened_meas _ _ _ _ _ _)).abs

theorem Switch.delta_angle (hs : Switch K A L r d d₀)
    (h₁ : L*r < d) (h₂ : L*r < d₀) (b : Angular) (e σ : Direction) :
    changeMask b L A r d d₀ e σ ≤ window b (A*r/(d+r)) (A*r/(d-r)) e σ := by
  have ha := hs.main
  have ha' := hs.other
  by_cases ht : bend e σ ∈ Ioc (A*r/(d+r)) (A*r/(d-r))
  · rw [window,if_pos ht,changeMask,abs_le]
    constructor
    · linarith only [opened_nn b L A r d e σ,opened_le b L A r d₀ e σ]
    linarith only [opened_nn b L A r d₀ e σ,opened_le b L A r d e σ]
  rw [window,if_neg ht,changeMask,opened,opened,if_pos h₁,if_pos h₂,wide,wide]
  rcases le_or_gt (bend e σ) (A*r/(d+r)) with hh|hh
  · rw [if_neg (not_lt.mpr (hh.trans ha.1)),if_neg (not_lt.mpr (hh.trans ha'.1)),
      sub_self,abs_zero]
  have hu := lt_of_not_ge fun hu => ht ⟨hh,hu⟩
  rw [if_pos (ha.2.trans_lt hu),if_pos (ha'.2.trans_lt hu),sub_self,abs_zero]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
