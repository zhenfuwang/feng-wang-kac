import FengWangKac.BoltzmannHSEbrTarget

/-! # Far-velocity angular cap estimate and spatial slab localization -/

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

variable {j j₀ : Direction → ℝ}

open scoped Classical
namespace Switch

theorem spill_bound (hs : Switch K A L r ‖x-w‖ d₀)
    (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hv : 1 ≤ ‖v-x‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hk : b (dot (incoming (x,w)) σ)*bend (incoming (x,w)) σ^3 ≤ G) :
    opened b L A r ‖x-w‖ (incoming (x,w)) σ * speed (v,w)^γ ≤
      spill G γ ‖x-w‖ := by
  have hh := comparable_power hγ hs.pos (ht.ratio ha hs.positive
    (by linarith [hs.room,hs.positive])).1
  have hi := (hs.far_target hv ha ht).2
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hi 3
  rw [mul_pow] at hu
  have h₀ := mul_le_mul_of_nonneg_left hu (b.nonneg (dot (incoming (x,w)) σ))
  have h₁ := mul_le_mul_of_nonneg_right hk (pow_nonneg (norm_nonneg (x-w)) 3)
  have h₂ : b (dot (incoming (x,w)) σ) ≤ 64*G*‖x-w‖^3 := by linarith only [h₀,h₁]
  exact (mul_le_mul ((opened_le _ _ _ _ _ _ _).trans h₂) hh
    (Real.rpow_nonneg (speed_nonneg _) _)
    ((b.nonneg _).trans h₂)).trans_eq
      (by unfold spill; ring)

theorem spill_event {U : Orthogonal}
    (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (hs : Switch K A L r ‖x-w‖ d₀)
    (hb : Charges b ν₀ G) (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hk : b (dot (incoming (x,w)) σ)*bend (incoming (x,w)) σ^3 ≤ G)
    {E : Set Direction} (he : Target x w v r σ → 0 ≤ dot (incoming (x,w)) σ →
      σ ∈ E ∧ v ∈ sheet x w r) :
    |opened b L A r ‖x-w‖ (incoming (x,w)) σ * swing γ ψ x (v,w) (turn U σ)| ≤
      (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v * E.indicator (fun _ => (1:ℝ)) σ := by
  have hn := mul_nonneg
    (show 0 ≤ (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v from
      indicator_nonneg (fun _ _ => spill_nn hb.size _ hs.pos) _)
    (show 0 ≤ E.indicator (fun _ => (1:ℝ)) σ from indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hz : opened b L A r ‖x-w‖ (incoming (x,w)) σ = 0
  · rw [hz,zero_mul,abs_zero]; exact hn
  by_cases hy : swing γ ψ x (v,w) (turn U σ) = 0
  · rw [hy,mul_zero,abs_zero]; exact hn
  have ht := hs.far_event hU hV hp hv hy
  have ha := (hb.folded _ (opened_ne hz).2.2).1
  obtain ⟨hσ,hv'⟩ := he ht ha
  have hr : 2*r ≤ ‖v-x‖ := by linarith [hs.short,hs.unit]
  rw [indicator_of_mem hv',indicator_of_mem hσ,mul_one,swing,move,hp.zero _ hr,
    sub_zero,← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (opened_nn _ _ _ _ _ _ _)
      (Real.rpow_nonneg (speed_nonneg _) _))]
  exact (mul_le_of_le_one_right (mul_nonneg (opened_nn _ _ _ _ _ _ _)
    (Real.rpow_nonneg (speed_nonneg _) _)) (hp.bound _)).trans (hs.spill_bound ht ha hv hγ hk)

theorem far_spread (hs : Switch K A L r ‖x-w‖ d₀)
    (hb : Charges b ν₀ G) (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖) (hγ : γ ∈ Icc (-3:ℝ) 0) :
    |pulse b L A r ‖x-w‖ γ ψ x v w| ≤
      (sheet x w r).indicator (fun _ => spread G γ r ‖x-w‖) v := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  obtain ⟨E,hE,hA,he⟩ := fiber_area hp.radius hs.room v
  let c := (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v
  have hc : 0 ≤ c := indicator_nonneg (fun _ _ => spill_nn hb.size _ hs.pos) _
  have hi := ((integrable_const (μ := surface) (1:ℝ)).indicator hE).const_mul c
  rw [pulse_turn hU]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (pulse_turn_int hU hb hp L A ‖x-w‖ γ).abs hi
      ((hb.cubic (incoming (x,w))).mono fun σ hk =>
        hs.spill_event hU hV hb hp hv hγ hk (he σ))).trans ?_)
  rw [integral_const_mul,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  refine (mul_le_mul_of_nonneg_left hA hc).trans_eq ?_
  unfold c spread
  by_cases hv' : v ∈ sheet x w r
  · rw [indicator_of_mem hv',indicator_of_mem hv']
  rw [indicator_of_notMem hv',indicator_of_notMem hv',zero_mul]

end Switch

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
