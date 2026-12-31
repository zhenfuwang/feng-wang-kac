import FengWangKac.BoltzmannLorentzTraceBall

/-! # Embedding the critical Lorentz condition into dyadic cap summability -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem Lorentz.summed (h : Lorentz f κ n q) (hf : Density f)
    (hi : Integrable (Relaxation.weight n f)) (hk : 2 ≤ κ) (hq : 1 ≤ q) :
    Summed f κ n q := by
  obtain ⟨L,hL,hs⟩ := h
  have hm := weight_meas hf n
  have hn := weight_nn hf n
  have hh := hL.tail hi hm hn hk hq hs
  have hp (i : ℕ) := mul_nonneg (by positivity : (0:ℝ) ≤ π*4/3)
    (ordinate_nn hL κ i)
  have hc := remainder_nn hn κ L
  have hd := add_power hp hc (one_pos.trans_le hq) (scalar (ordinate_nn hL κ)
    (by positivity : (0:ℝ) ≤ π*4/3) hs) hh
  have hy (i : ℕ) := add_nonneg (hp i) (hc i)
  refine ⟨_,fun i => mul_nonneg (by positivity : (0:ℝ) ≤ 3^n) (hy i),
    fun i x => ?_,scalar hy (by positivity) hd⟩
  refine (localize hf hi (radius_pos i) (radius_one i) x).trans ?_
  exact (mul_le_mul_of_nonneg_left (ball hL hi hm hn κ i x)
    (by positivity : (0:ℝ) ≤ 3^n)).trans_eq (mul_assoc _ _ _).symm

theorem Lorentz.gain (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m)
    (h : Lorentz (u T) κ n (index m)) :
    ∃ j > κ, ∃ K, Growth (u T) 0 K j := by
  obtain ⟨M,_,hh⟩ := hl.moment n hi.1
  have hp := hi.pos hk
  have hs := h.summed (hl.density _ hT.le) (hh _ hT.le).integrable hk (index_gt hp).le
  exact trade_gain hl hb he hk hT hi (hs.thin.trade (hl.density _ hT.le) (by linarith) hp)

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
