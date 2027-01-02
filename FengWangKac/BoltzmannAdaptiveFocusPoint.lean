import FengWangKac.BoltzmannAdaptiveFocusScale
import FengWangKac.BoltzmannAdaptiveFocusMotion

/-! # Two bounds for peak motion at high pressure, with and without the plate condition -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

open RibbonPatch

def target (γ G H L K c N ε : ℝ) :=
  (nearCharge γ G H L K + c*K + N/(ε/K))/c

theorem point (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hr : 0 < r) (hu : 16^6*r ≤ 1)
    (hε : 0 < ε) (hN : 0 < N) (hB : 1 ≤ B) (hz : 16 ≤ Z) (hq : 16*16^6 ≤ Z^3)
    (hn : 1 ≤ n) (hs : Slope n C) (h₀ : Tilt n H)
    (hcost : cost γ G H (16^6) C K κ (ν₀/6) (2^κ*B+1) ≤ W) (hW : 0 ≤ W)
    (hc : Margin l D ν₀ G ε δ η J ξ)
    (h : Wide G (C*K) K ν₀ J ξ A L Q c) (hQ : Q ≤ Z^3)
    (ha : B*CriticalBand.factor κ K (ν₀/6)*(max 1 (K/ε)*Z^3)^(ν₀/6) ≤ Z^ν₀/2)
    (hv : B*(1+2^κ*(target γ G H L K c N ε+CriticalBand.factor κ K (ν₀/6)*L^(ν₀/6))) ≤ Z^ν₀/2)
    (h₁ : 1 + pressure f r κ y ≤ B*Z^ν₀)
    (h₂ : Z^ν₀ ≤ B*(1 + pressure f r κ y))
    (hx : Peak n (Z^3*r) r y f x)
    (hi : Integrable (test f x r) (full b γ).law)
    (hz' : ε*r^κ ≤ maximum n (Z^3*r) r y f) :
    r^ν₀*(shade n (Z^3*r) y x * CapMass.motion b γ f x r) ≤ W*r^κ ∧
      (Level f κ δ η J r →
        r^ν₀*(shade n (Z^3*r) y x * CapMass.motion b γ f x r) ≤ -(N*r^κ)) := by
  have hZ : 0 < Z := by linarith
  have hK := hm.pos
  have hd := h.discount
  have hl : 0 < L := by linarith [h.far,h.large]
  have hα := hb.exponent.1
  have hq' : 0 < Z^3 := by positivity
  have hw := enlarge h (zero_le_one.trans hg.size)
    (mul_nonneg (zero_le_one.trans hs.size) hK.le) hK.le hα hQ
  obtain ⟨h₃,h₄,h₅⟩ := position hm hr hq' hn hε hx hz'
  obtain ⟨hp,hv'⟩ := AdaptiveFocus.compare hm hα hk hr hB (le_max_left _ _) (by linarith)
    hl ha hv h₁ h₂ h₅
  have hS := shade_pos (mul_pos hq' hr) n x y
  rw [mul_left_comm]
  constructor
  · have hh := AdaptiveFocus.motion (α := ν₀/6) hg ⟨hα,hν⟩ hγ hk he hm hr hz rfl hu (by ring) hq hx hs h₀ hp hi
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hcost
      (Real.rpow_nonneg hr.le κ))) hS.le).trans ?_
    exact mul_le_of_le_one_left (by positivity) (shade_le (mul_pos hq' hr) n x y)
  intro hlev
  have hh := RibbonPatch.motion hb hg hγ hk he hm hlev hc hs h₀ hw hr hx h₃ hi
  unfold target at hv'
  have ht := (div_le_iff₀' hd).mp hv'
  have hm' : r^ν₀*CapMass.motion b γ f x r ≤ -(N/(ε/K)*r^κ) := by
    linarith only [hh,mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hr.le κ)]
  refine (mul_le_mul_of_nonneg_left hm' hS.le).trans ?_
  rw [mul_neg,neg_le_neg_iff,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity : 0 < ε/K)).mp
    (le_rfl : N/(ε/K) ≤ N/(ε/K)) |>.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))) (by positivity)

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
