import FengWangKac.BoltzmannCriticalBandExclude

/-! # Bounded pressure on every cap carrying positive critical mass -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

/-- A pressure bound is only required where a critical cap is large. The time delay,
    spatial center and constants are explicit in the quantifiers. -/
theorem high (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hp : (κ-3)*(1-P) = κ)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X)
    (hε : 0 < ε) :
    ∃ B ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, ∀ y,
      ε*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ B := by
  have hu : κ ≤ 3 := by linarith [S.soft.1,hb.exponent.1]
  have hk' : 0 < κ := by linarith
  let K := max 1 (π*4/3+X)
  have hm : ∀ t ∈ Icc s T, Mass (u t) κ K :=
    fun t ht => of_decay (hl.density _ (hs.trans ht.1)) (hw _ ht) hp
  obtain ⟨G,hg⟩ := charges hb hν
  obtain ⟨δ,B,hδ,hB,hwin⟩ := window hl hb hg hν hk hu he hs (le_max_left _ _) hm
  obtain ⟨Q,d,A,hQ,hd,hpen⟩ := penalized hl hb hg hν hk' hu he hp hs hm hw
    (show 3 ≤ 3 from le_rfl) hε
  have hsmall : Tendsto (fun r : ℝ => δ*r^ν₀) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (Real.continuousAt_rpow_const 0 ν₀
      (Or.inr hb.exponent.1.le)).continuousWithinAt (s := Ioi 0)
    simpa [Real.zero_rpow hb.exponent.1.ne'] using h₁.tendsto.const_mul δ
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.eventually (gt_mem_nhds (sub_pos.mpr hτ)))).exists
  refine ⟨max 0 (B*(1+(A+K/δ)/d)),le_max_left _ _,a,ha,?_⟩
  intro t ht r hr y hz
  have ht' := hs.trans (hτ.le.trans ht.1)
  have h₁ := (centered (hl.density _ ht') (mul_pos (zero_lt_one.trans_le hQ) hr.1)
    hr.1 (by norm_num : 1 ≤ 3) y)
  have h₂ : s ≤ t-δ*r^ν₀ := by
    have h₃ : δ*r^ν₀ ≤ δ*a^ν₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hr.2 hb.exponent.1.le) hδ.le
    change δ*a^ν₀ < τ-s at ha'
    linarith [ht.1]
  have h := exclude hl hs hm hwin hpen (by norm_num) hδ hB hQ hd hε hr.1 ht.2 h₂ (hz.trans_le h₁)
  exact le_trans (by linarith only [h] : pressure (u t) r κ y ≤ B*(1+(A+K/δ)/d)) (le_max_right _ _)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
