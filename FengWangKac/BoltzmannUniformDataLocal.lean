import FengWangKac.BoltzmannWeakNeighborhoodInterval
import FengWangKac.BoltzmannThermalCoolingInitial

/-! # One classical lifespan across a kinetic interval without a uniform Fisher bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

theorem start (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X ≥ (1:ℝ), ∃ T ∈ Ioc (0:ℝ) 1,
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
        γ ∈ Icc γ₀ γ₂ → γ+ν₀ < -2 →
        Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        HighTail.Weak f P 1 W₀ → moment (2*(n+6)) f ≤ N₀ →
        ∃ q c C' a' A L', q 0 = f ∧ LogSolution b γ q T c C' a' A L' ∧
          ∀ t ∈ Icc 0 T, Decay (q t) P X := by
  have hP : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₀+ν₀))
    (by linarith only [h₀.1,hb.exponent.1])
  have hq₀ : P*(3+γ₀) < 3 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hle]) hP.le).trans_lt hq
  obtain ⟨_,h⟩ := ThermalTail.range h₀ hb hc hp hq₀
  obtain ⟨n,hn⟩ := Neighborhood.common h₀ h₂ hle hb hc hp hq
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,_,hx⟩ := allowance h.high W₀ 1
  obtain ⟨R,B,K,V₀,hV,hh⟩ := hn X hX N₀
  have hK := (hh γ₀ (left_mem_Icc.mpr hle)).prices.positive
  have hX' := one_pos.trans_le hX
  have hv := one_pos.trans_le hV
  have ht := duration_pos b γ₀ P (mul_pos hK hX') hX' hv
  refine ⟨X,hX,min _ 1,⟨lt_min ht one_pos,min_le_right _ _⟩,?_⟩
  intro γ Λ C a L f hf he hc' hg hd hw hm
  have hγ : VerySoft γ := ⟨h₀.1.trans_le he.1,he.2.trans h₂.2⟩
  have hp' : 3 < P*(3+γ+ν₀) :=
    hp.trans_le (mul_le_mul_of_nonneg_left (by linarith only [he.1]) hP.le)
  have hle' : duration b γ₀ P (K*X) X V₀ ≤ duration b γ P K X V₀ :=
    div_le_div_of_nonneg_left (HighTail.threshold_pos b).le (rate_pos γ P hK hX' hv)
      (rate_uniform h₀ hγ he.1 hP hK hX hV)
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc'.le
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  obtain ⟨⟨q,c,C',a',A,L',hi,hu⟩,hd'⟩ := (hh γ he).through hl hb hf hg hd hc' hp'
    (hx (density hf.slice) hw) hm (lt_min ht one_pos)
    (fun _ _ _ _ _ _ _ hlt _ _ => Or.inl (hlt.trans ((min_le_left _ _).trans hle')))
  exact ⟨q,c,C',a',A,L',hi,hu,fun t ht' => decay_eq (hl.agreement hu hi ht') (hd' t ht')⟩

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
