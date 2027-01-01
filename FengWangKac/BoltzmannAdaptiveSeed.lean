import FengWangKac.BoltzmannAdaptiveNarrow

/-! # Choosing the spatial scale, duration and height of a critical excess test -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

structure Seed (u : ℝ → Velocity → ℝ) (κ ν₀ T U a₀ K ρ m : ℝ) : Prop where
  radius : 0 < a₀
  unit : a₀ ≤ 1
  time : a₀^ν₀ ≤ T
  height : 1 ≤ K
  scale : m ∈ Ioc (0:ℝ) 1
  volume : π*4/3*m^(κ-3) ≤ K/4
  coarse : 1 ≤ K*a₀^κ
  pos : 0 < ρ
  small : ρ ≤ m^ν₀/4
  width : ρ ≤ ((2:ℝ)^ν₀-1)/4*m^ν₀
  delay : U*(16*K)^2*ρ ≤ K/2
  excess : ∀ r ∈ Ioc 0 a₀, ∀ t : ℝ, T-(m*r)^ν₀ ≤ t-ρ*r^ν₀ → t ≤ T →
    (∫ z in Ioc (t-ρ*r^ν₀) t, Superlevel.tail ((m*r)^(κ-3)) (u z)) ≤
      K/8*r^κ*(ρ*r^ν₀)

theorem Averages.seed (h : Averages u κ ν₀ T X r₀) (hν : 0 < ν₀) (hT : 0 < T)
    (hk : 0 < κ) (hU : 0 < U) : ∃ a₀ K ρ m, Seed u κ ν₀ T U a₀ K ρ m := by
  let a := min (min 1 r₀) (T^(ν₀⁻¹))
  have hr := h.radius
  have ha : 0 < a := by unfold a; positivity
  have h₀ : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : a ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h₂ : a^ν₀ ≤ T := (Real.rpow_le_rpow ha.le (min_le_right _ _) hν.le).trans_eq
    (Real.rpow_inv_rpow hT.le hν.ne')
  let δ := min (min (1/4) (((2:ℝ)^ν₀-1)/4)) (1/(512*U))
  have hv := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hν
  have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr hv; positivity
  have hd : δ ≤ 1/(512*U) := min_le_right _ _
  obtain ⟨m,⟨hm,hm'⟩,hx⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (small_cost (add_pos hν hk) (show 0 < δ/8 by positivity) X)).exists
  let B := max (max 1 (π*4/3*m^(κ-3)*4)) ((a^κ)⁻¹)
  let K := max B ((m^ν₀)⁻¹)
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hK : B ≤ K := le_max_left _ _
  have hK' := hB.trans hK
  have hK₀ := zero_lt_one.trans_le hK'
  let ρ := δ/K
  have hp : 0 < ρ := by unfold ρ; positivity
  have he : K*ρ = δ := mul_div_cancel₀ δ hK₀.ne'
  have hw : ρ ≤ δ*m^ν₀ := by
    rw [show ρ = δ/K by rfl,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ hK₀ (by positivity)).mpr (le_max_right _ _)) hδ.le
  have hs : ρ ≤ m^ν₀/4 := by
    linarith only [hw,mul_le_mul_of_nonneg_right (show δ ≤ 1/4 from
      (min_le_left _ _).trans (min_le_left _ _)) (Real.rpow_nonneg hm.le ν₀)]
  refine ⟨a,K,ρ,m,ha,h₀,h₂,hK',⟨hm,hm'⟩,?_,?_,hp,hs,hw.trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)),
    ?_,?_⟩
  · linarith only [show π*4/3*m^(κ-3)*4 ≤ K from (le_max_right _ _).trans
      ((le_max_left _ _).trans hK)]
  · exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < a^κ)).mp ((le_max_right _ _).trans hK)
  · rw [← he] at hd
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hd) hK₀.le]
  · intro r hr' t ht ht'
    have hr₁ := hr'.1
    have hr₂ := (mul_le_of_le_one_left hr₁.le hm').trans (hr'.2.trans h₁)
    refine (h.total _ ⟨by positivity,hr₂⟩ _ _ ht (sub_le_self _ (by positivity)) ht').trans ?_
    rw [Real.mul_rpow hm.le hr₁.le,Real.mul_rpow hm.le hr₁.le]
    rw [Real.rpow_add hm,← he] at hx
    linarith only [mul_le_mul_of_nonneg_right hx
      (mul_nonneg (Real.rpow_nonneg hr₁.le κ) (Real.rpow_nonneg hr₁.le ν₀))]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
