import FengWangKac.BoltzmannThermalTailGlobal
import FengWangKac.BoltzmannISVCorollary

/-! # Near-equilibrium regularity and uniform entropic chaos with no common peak or Fisher bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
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

theorem distribution (h : Decay f P X) (hf : Density f) (hM : 0 < M) :
    M^P*volume.real {v | M < f v} ≤ 2^P*X := by
  rw [← HighTail.size_volume hf]
  refine (mul_le_mul_of_nonneg_left (size_estimate hf hM (h _ (half_pos hM)))
    (by positivity : 0 ≤ M^P)).trans_eq ?_
  rw [Real.rpow_neg hM.le,mul_comm _ (_ * _),mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

/-- Only one initial velocity moment and the weak distribution above level one enter the
entropy threshold at fixed collision parameters and temperature. -/
theorem _root_.FengWangKac.Boltzmann.ISV.near_weak
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3) (hT : 0 < τ) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X > (0:ℝ), ∃ η > (0:ℝ),
      ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃w : Velocity⦄
        (hf : Datum f C a L), ISV.Criterion (unfolded b) γ ν₀ Λ →
        (∀ M ≥ (1:ℝ), M^P*volume.real {v | M < f v} ≤ W₀) →
        moment (2*(n+6)) f ≤ N₀ →
        velocityEntropy f (thermal τ w) ≤ η →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          ∀ t ≥ (0:ℝ), ∀ M > (0:ℝ), M^P*volume.real {v | M < q t v} ≤ X := by
  obtain ⟨n,hn⟩ := choose hγ hb hc hp hq
  obtain ⟨_,h⟩ := range hγ hb hc hp hq
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,ha,hx⟩ := allowance h.high W₀ ((thermalScale τ)^(P-1))
  obtain ⟨R,B,K,V₀,hV,hh⟩ := hn X hX N₀
  have hv := zero_lt_one.trans_le hV
  have hX' := zero_lt_one.trans_le hX
  refine ⟨2^P*X,by positivity,(V₀^(1-P))^2/2,by positivity,?_⟩
  intro Λ C a L f w hf hg hw hm he Z
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg.gap hg.square hc.le
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have h₀ : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have hw' : HighTail.Weak f P 1 W₀ := by
    intro M hM
    rw [HighTail.size_volume h₀]
    exact hw _ hM
  obtain ⟨q,hs,hu,_,hz⟩ := hh.all hl hb hf hg.gap hg.square hc hp (hx h₀ hw')
    hm hT hV ha he
  refine ⟨q,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
    hu.entropy,hu.lower,hu.chaos,fun t ht M hM => distribution (hz t ht) ?_ hM⟩
  obtain ⟨c,C',a',B',hr⟩ := hu.solution t ht
  have hf' := (hr.slice _ (right_mem_Icc.mpr ht)).density
  exact ⟨(hr.slice _ (right_mem_Icc.mpr ht)).continuous.measurable,fun v => (hf'.pos v).le,hf'.integrable,hf'.mass⟩

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
