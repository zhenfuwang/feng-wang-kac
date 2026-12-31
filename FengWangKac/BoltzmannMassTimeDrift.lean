import FengWangKac.BoltzmannMassTimeFrequency

/-! # Speed of loss at the peak of a cap -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def lossCost (f : Velocity → ℝ) (G : ℝ) (P₂ : RightPeak.Powers γ ν₀ A) :=
  nearCost γ G * 4^6 * 8 + 128*CapMass.tailCost γ ν₀ G * fee f P₂

theorem cost_nn (P₂ : RightPeak.Powers γ ν₀ A) (hν : 0 < ν₀)
    (hγ : VerySoft γ) (hG : 0 ≤ G) (f : Velocity → ℝ) : 0 ≤ lossCost f G P₂ :=
  add_nonneg (mul_nonneg (mul_nonneg (nearCost_nonneg hγ hG) (by positivity))
    (by norm_num)) (mul_nonneg (by unfold CapMass.tailCost; positivity) (fee_pos f P₂ hν).le)

theorem motion_estimate (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hG : Charges b ν₀ G) (hr : 0 < r) (hK : 1 ≤ K)
    (hg : Growth (u t) (2*r) K (2+P₂.p))
    (hs : r ≤ R) (hu : K*R^P₂.p ≤ 1) (hx : AtPeak (u t) R x) :
    -CapMass.motion b γ (u t) x R ≤
      (8 * lossCost f G P₂ * (K*R^P₂.p)^P₂.q * (K*R^P₂.p * R^2)) / R^A := by
  have hR := hr.trans_le hs
  have hk := one_pos.trans_le hK
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by
    have hp := mul_pos P₂.ppos (P₂.pos.trans P₂.high)
    linarith only [index_gt P₂,P₂.sub,hp]
  have hi := CapMass.test_int hl hb hν' ht hR x
  have hd := hl.density t ht
  have hG' := zero_le_one.trans hG.size
  have hc := nearCost_nonneg S.soft hG'
  have hm := hx.eq.symm.trans_le (coarse_base P₂ hd hr hK hg hs)
  have h₁ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.rpow_nonneg hR.le ν₀)).trans
    ((scaled_local hi hd hG S.soft hR (le_refl 4) hx (index P₂)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (local_ratio hR P₂.qsub ⟨by positivity,hu⟩ hm (A-ν₀))
        (show 0 ≤ nearCost γ G * 4^6 by positivity)) (CapMass.cap_nonneg hd R x)))
  have h₂ := outer_integral hi hd hG S.soft hν' hR (le_refl 4) hx (index P₂)
    (frequency hl ht hf P₂ hν hr hK hg hs x)
  have h₃ : R^ν₀ * -CapMass.motion b γ (u t) x R ≤
      lossCost f G P₂ * ((K*R^P₂.p)^P₂.q * R^(-(A-ν₀))) * LocalMass.sample (CapMass.cap R) (u t) x := by
    rw [split_motion hi 4,neg_add,mul_add]
    refine (add_le_add h₁ h₂).trans_eq ?_
    unfold lossCost
    ring
  have hcost := cost_nn P₂ hν S.soft hG' f
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < R^ν₀)).mp (h₃.trans
    ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_))
  rw [show -(A-ν₀) = ν₀-A by ring,Real.rpow_sub hR]
  ring

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
