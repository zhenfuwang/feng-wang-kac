import FengWangKac.BoltzmannHSEamEvent

/-! # Angular integration of the wide sector -/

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

def spread (G γ r d : ℝ) := spill G γ d * (12*π*(32*r/d)^2)

theorem spread_nn (hG : 1 ≤ G) (γ r : ℝ) (hd : 0 < d) : 0 ≤ spread G γ r d :=
  mul_nonneg (spill_nn hG _ hd) (by positivity)

theorem angular_major (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0) (hs : 0 < s) (X : ℝ)
    (v : Velocity) :
    gate X x * portion (major b s) γ ψ x (v,w) ≤
      512*‖x-w‖^γ * (∫ σ, arrival b X r s x w v σ ∂surface) +
        (sheet x w r).indicator (fun _ => spread G γ r ‖x-w‖) v +
      64*‖x-w‖^γ * shieldLoss X r x v * (G*s^(-ν₀)) := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  obtain ⟨E,hE,hA,he⟩ := fiber_area hp.radius hd v
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := by linarith
  let F := fun σ => major b s (v,w) σ * swing γ ψ x (v,w) σ
  have hi : Integrable F surface := (major_part b s).int hb hp γ x (v,w)
  have hj : Integrable (fun σ => F (turn U σ)) surface :=
    ((turn_preserving U).integrable_comp_emb (turn U).measurableEmbedding).mpr hi
  have h₁ := (arrival_int hb X r x w v hs).const_mul (512*‖x-w‖^γ)
  let c := (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v
  have hc : 0 ≤ c := indicator_nonneg (fun _ _ => spill_nn hb.size _ hd') _
  have h₂ := ((integrable_const (μ := surface) (1:ℝ)).indicator hE).const_mul c
  have h₃ := (hb.long (incoming (x,w)) hs).scale
    (show 0 ≤ 64*‖x-w‖^γ * shieldLoss X r x v from
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => gate_nn _ _) _))
  change gate X x * (∫ σ, F σ ∂surface) ≤ _
  rw [← (turn_preserving U).integral_comp' F,← integral_const_mul]
  have hb' := integral_mono_ae (hj.const_mul (gate X x)) ((h₁.add h₂).add h₃.integrable)
    ((hb.cubic (incoming (x,w))).mono (fun σ hk =>
      wide_bound hb hp hd hγ hU hV hk (he σ) X s))
  refine hb'.trans ((integral_add (h₁.add h₂) h₃.integrable).le.trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,
    integral_const_mul,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  refine add_le_add (add_le_add le_rfl ?_) h₃.le
  refine (mul_le_mul_of_nonneg_left hA hc).trans_eq ?_
  unfold c spread
  by_cases hv : v ∈ sheet x w r
  · rw [indicator_of_mem hv,indicator_of_mem hv]
  rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_mul]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
