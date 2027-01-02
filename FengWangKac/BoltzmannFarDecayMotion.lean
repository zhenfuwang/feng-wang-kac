import FengWangKac.BoltzmannFarDecayCoercive

/-! # A local maximum inequality using critical mass at coarser scales -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

theorem outer (hw : Watch f x r R Q E U)
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (_hg : Charges b ν₀ G)
    (_hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ)
    (hc : 0 < c₀) (hF : Coercive b γ ν₀ G l c₀ f K L r κ B n) (hB : 1 ≤ B) (hP : CapMass.Growth f (L*r) B κ)
    (hα : 6*α = ν₀) (hL : L = J^6) (hQ : Q = Z₁^3) (hz : J ≤ Z₁)
    (hz' : Z₁^6*r = 1) (hU : U ≤ E*Z₁^ν₀)
    (h : Geometry Y R K J L Q) (hr : 0 < r) (hu : 16*L*r ≤ 1)
    (hY : 1+‖x‖ ≤ Y) (hx : Peak n (Q*r) r y f x) (hs : Slope n C) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x L r)ᶜ +
      rate c₀ (l/2) ν₀ Y * K^(-ν₀) * sample (CapMass.cap r) f x ≤
      factor G C * E * (toll B κ α * L^(-α)) + c₀/8^3*G*blurCharge * K^(-3-ν₀) * (2*E) := by
  have hR := h.radius
  have hq := zero_lt_one.trans_le h.wide
  have ha := mul_pos (zero_lt_one.trans_le hR) hr
  have hX : 0 < 1+‖x‖ := by positivity
  have hK := zero_lt_one.trans_le h.band
  have hm := mul_le_mul_of_nonneg_right hY hK.le
  have hj : 16 ≤ J := by linarith [h.enlarge,h.window,one_le_mul_of_one_le_of_one_le h.base h.band]
  have h₁ (A : ℝ) (ha : A ∈ Icc J Z₁) :
      Allowance (CapMass.cap r) f x r A (Z₁^3) (C*E) E U := by
    rw [← hQ]
    apply hw.allowance hf hr hR (by linarith [ha.1]) _ hx hs
    rw [hQ]
    have h₁ := pow_le_pow_right₀ (show 1 ≤ Z₁ by linarith) (by decide : 2 ≤ 3)
    nlinarith [ha.2,ha.1]
  have h₂ := (returned hf ha (x := x) (s := 32*(1+‖x‖)*K*r) (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h.enlarge]) hr.le)).trans
      (mul_le_mul_of_nonneg_left (hw.local_cap x (by rw [sub_self,norm_zero]; positivity))
        (by norm_num))
  have hz₀ := CapMass.cap_nonneg hf r x
  have hf' := hF hγ hf (probe_cap hr) rfl hz₀ rfl hk hα h₁
    (zero_le_one.trans hs.size) hU h.band (by linarith [h.enlarge,h.window]) hz hz' hu
    (by rw [← hQ]; exact h.shift) rfl (peak_control hf hr h hY hx) h₂
    hB hP hL hi
  have hn := negative_pos (half_pos hb.lower_pos) ν₀
  have hh := div_le_div_of_nonneg_left (show 0 ≤ c₀/8^3*negative (l/2) ν₀ by positivity)
    (pow_pos hX 3) (pow_le_pow_left₀ hX.le hY 3)
  rw [far_eq hi L]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^(-ν₀))) hz₀)).trans hf'

def chargesTotal (N H C G c₀ B κ ν₀ α L K E : ℝ) :=
  N * L^6 * (2*H*E)^2 +
    (factor G C * E * (toll B κ α * L^(-α)) + c₀/8^3*G*blurCharge * K^(-3-ν₀) * (2*E))

theorem both (hw : Watch f x r R Q (E*r^κ) (U*r^κ))
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ) (he : -(γ+ν₀) ≤ κ)
    (hc : 0 < c₀) (hF : Coercive b γ ν₀ G l c₀ f K L r κ B n) (hB : 1 ≤ B) (hP : CapMass.Growth f (L*r) B κ)
    (hα : 6*α = ν₀) (hL : L = J^6) (hQ : Q = Z₁^3) (hz : J ≤ Z₁)
    (hz' : Z₁^6*r = 1) (hU : U ≤ E*Z₁^ν₀)
    (h : Geometry Y R K J L Q) (hr : 0 < r) (hu : 16*L*r ≤ 1)
    (hY : 1+‖x‖ ≤ Y) (hx : Peak n (Q*r) r y f x) (hs : Slope n C) (h₀ : Tilt n H) :
    r^ν₀ * CapMass.motion b γ f x r +
      rate c₀ (l/2) ν₀ Y * K^(-ν₀) * sample (CapMass.cap r) f x ≤
      chargesTotal (CapMass.nearCost γ G) H C G c₀ B κ ν₀ α L K E * r^κ := by
  have hn := hw.near hi hf hg hγ h₀ hr h.cover h.radius h.shift hx
  have hp := outer hw hi hf hb hg hν hγ hk hc hF hB hP hα hL hQ hz hz'
    (by rw [mul_right_comm E]; exact mul_le_mul_of_nonneg_right hU (by positivity)) h hr hu hY hx hs
  have hr' : r ≤ 1 := by
    have h₁ : 1 ≤ 16*L := by linarith [h.cover]
    exact (le_mul_of_one_le_left hr.le h₁).trans hu
  have hm : r^ν₀*r^γ*r^κ ≤ 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr]
    exact Real.rpow_le_one hr.le hr' (by linarith only [he])
  rw [split_motion hi L,mul_add,add_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn)
    (Real.rpow_nonneg hr.le _)) hp).trans ?_
  rw [chargesTotal,add_mul]
  refine add_le_add ?_ (le_of_eq (by ring))
  calc
    _ = CapMass.nearCost γ G * L^6 * (2*H*E)^2 * r^κ * (r^ν₀*r^γ*r^κ) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by
      have := CapMass.nearCost_nonneg hγ (zero_le_one.trans hg.size); positivity) hm

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
