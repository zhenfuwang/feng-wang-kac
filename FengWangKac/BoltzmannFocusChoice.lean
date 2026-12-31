import FengWangKac.BoltzmannFocusParameters

/-! # A fixed dilation with uniform damping, localization and attenuation -/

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

structure Parameters (n : ℕ) (κ ν₀ N H C G c₀ P Y δ d ε R K A L Q : ℝ) : Prop where
  geometry : Geometry Y R K A L Q
  strict : 1 < R
  positive : 0 < ε
  errors : errorSum N H C G c₀ P ν₀ L A K Q (localSize n ε R κ) (remoteSize P R κ) ≤
    d/2*K^(-ν₀)*ε
  locate : (1/R^2)^n * remoteSize P R κ < ε
  initial : exp (-(d/2*K^(-ν₀)*δ*R^ν₀)) * remoteSize P R κ ≤ ε

theorem Indices.parameters (w₀ : Indices κ ν₀) (hY : 1 ≤ Y) (hd : 0 < d)
    (hδ : 0 < δ) (hν : 0 < ν₀) (hp : 0 < P) (hε : 0 < ε₀) (N H C G c₀ : ℝ) :
    ∃ ε ≤ ε₀, ∃ R K A L Q, Parameters w₀.n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q := by
  obtain ⟨ρ,hr,hg,he,hl,ha,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    ((w₀.geometry hY).and ((w₀.error_le N H C G c₀ P hd).and ((w₀.localize P).and
      ((w₀.attenuation hd hδ hν hp).and (LocalMass.small_cost w₀.scale hε 1)))))).exists
  rw [one_mul] at hu
  refine ⟨_,hu,_,_,_,_,_,hg,?_,Real.rpow_pos_of_pos hr.1 _,he,hl,ha⟩
  rw [Real.rpow_neg hr.1.le,Real.rpow_one]
  exact (one_lt_inv₀ hr.1).mpr hr.2

theorem shade_tail (hr : 0 < r) (hq : 0 < Q) (hR : 0 < R) (hx : Q*(R*r) ≤ ‖x-y‖)
    (n : ℕ) : shade n (Q*r) y x ≤ (1/R^2)^n := by
  have ha := mul_pos hq hr
  apply pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (square_pos ha _).le)
  rw [div_le_div_iff₀ (square_pos ha _) (by positivity : 0 < R^2)]
  rw [← mul_pow,one_mul,show Q*r*R = Q*(R*r) by ring]
  exact (pow_le_pow_left₀ (by positivity) hx 2).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem Parameters.position
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (hf : Density f) (hr : 0 < r)
    (hs : sample (CapMass.cap r) f x ≤ remoteSize P R κ*r^κ)
    (hz : ε*r^κ ≤ focused n (Q*r) r y f x) : ‖x-y‖ ≤ Q*(R*r) := by
  have hq := zero_lt_one.trans_le hw.geometry.wide
  have hR := zero_lt_one.trans hw.strict
  by_contra! h
  have hh := mul_le_mul (shade_tail hr hq hR h.le n) hs
    (CapMass.cap_nonneg hf _ _) (by positivity)
  have ht := hz.trans hh
  rw [← mul_assoc] at ht
  exact hw.locate.not_ge (le_of_mul_le_mul_right ht (Real.rpow_pos_of_pos hr _))

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
