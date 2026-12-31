import FengWangKac.BoltzmannHSEamEffect

/-! # Integrating the wide-angle effect on a slab and two translated balls -/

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

theorem indicator_price (hf : Density f) {E : Set Velocity} (he : MeasurableSet E) (c : ℝ) :
    Expected volume (fun v => f v * E.indicator (fun _ => c) v)
      (c * ∫ v in E, f v) := by
  have hh : (fun v => f v * E.indicator (fun _ => c) v) = fun v => c * E.indicator f v := by
    funext v
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv,indicator_of_mem hv,mul_comm]
    rw [indicator_of_notMem hv,indicator_of_notMem hv,mul_zero,mul_zero]
  rw [hh]
  exact ⟨(hf.integrable.indicator he).const_mul _,by rw [integral_const_mul,integral_indicator he]⟩

theorem slab_price (hf : Regular f ν₀ X B P) (hr : 0 < r) (hG : 1 ≤ G)
    (hd : 0 < ‖x-w‖) (γ : ℝ) :
    Expected volume (fun v => f v * (sheet x w r).indicator
      (fun _ => spread G γ r ‖x-w‖) v) (spread G γ r ‖x-w‖ * (B*(16*r))) :=
  (indicator_price hf.basic (slab_meas _ _ _) _).trans
    (mul_le_mul_of_nonneg_left (hf.flat _ _ _ (by positivity)) (spread_nn hG _ _ hd))

theorem loss_price (hf : Slice f ν₀ X B P) (hc : Cap f X r B Z)
    (hu : 32*r ≤ √r) (x : Velocity) :
    Expected volume (fun v => f v * shieldLoss X r x v) (5120*2^3*Z) :=
  (indicator_price hf.basic measurableSet_closedBall _).trans
    (hc.remote hf (by norm_num : (1:ℝ) ≤ 2) (by linarith [hc.radius]) x)

def wideCost (G : ℝ) := (512 * (5120*16^3) + 64*(5120*2^3)) * G

theorem wide_nn_cost (hG : 1 ≤ G) : 0 ≤ wideCost G := by unfold wideCost; positivity

theorem major_transfer (hb : Charges b ν₀ G) (hf : Regular f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hγ : γ = -2-2*ν₀)
    (hu : 32*r ≤ √r) (hd : 32*r ≤ ‖x-w‖) (hs : 0 < s) :
    partialRate (major b s) γ X ψ f x w ≤
      wideCost G * ‖x-w‖^γ * s^(-ν₀) * Z + spread G γ r ‖x-w‖ * (B*(16*r)) := by
  have hr := hp.radius
  have hG := hb.size
  have hd' : 0 < ‖x-w‖ := by linarith
  have h₁ := (arrival_rate hb hf.toSlice hc hu hs x w).scale
    (show 0 ≤ 512*‖x-w‖^γ by positivity)
  have h₂ := slab_price hf hr hG hd' γ
  have h₃ := (loss_price hf.toSlice hc hu x).scale
    (show 0 ≤ 64*‖x-w‖^γ*(G*s^(-ν₀)) by positivity)
  have hi := ((major_part b s).along hb hγ hf.toSlice hp x w).const_mul (gate X x)
  have hh := (h₁.add h₂).add h₃
  rw [partialRate,← integral_const_mul]
  refine (integral_mono hi hh.integrable ?_).trans (hh.le.trans_eq (by unfold wideCost; ring))
  intro v
  dsimp only
  rw [mul_left_comm (gate X x)]
  exact (mul_le_mul_of_nonneg_left
    (angular_major hb hp hd (endpoint_soft ⟨hf.positive,hf.below⟩ hγ) hs X v)
    (hf.basic.nonneg v)).trans_eq (by ring)

def slabCost (G B : ℝ) := 4096*G*(12*π*32^2)*(16*B)

theorem slab_cost_nn (hG : 1 ≤ G) (hB : 1 ≤ B) : 0 ≤ slabCost G B := by
  unfold slabCost
  positivity

theorem spread_eq (hd : 0 < d) (G B γ r : ℝ) :
    spread G γ r d * (B*(16*r)) = slabCost G B * r^3 * d^(γ+1) := by
  rw [spread,spill,slabCost,Real.rpow_add_one hd.ne']
  field_simp

theorem major_price (hb : Charges b ν₀ G) (hf : Regular f ν₀ X B P)
    (hp : Probe r ψ) (hc : Cap f X r B Z) (hγ : γ = -2-2*ν₀)
    (hu : 32*r ≤ √r) (hd : 32*r ≤ ‖x-w‖) (hA : 1 ≤ A) :
    r^ν₀ * (f w * partialRate (major b (A*r/‖x-w‖)) γ X ψ f x w) ≤
      wideCost G * A^(-ν₀) * Z * weightedMass f x ν₀ w +
      slabCost G B * r^(3+ν₀) * (f w * fee γ (x,w)) := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := by linarith
  have hh := major_transfer hb hf hp hc hγ hu hd (by positivity : 0 < A*r/‖x-w‖)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hf.basic.nonneg w))
    (by positivity : 0 ≤ r^ν₀)).trans_eq ?_
  rw [spread_eq hd',weightedMass,norm_sub_rev w x,Real.rpow_add hr 3 ν₀,
    Real.rpow_ofNat,fee,show speed (x,w) = ‖x-w‖ from rfl]
  have hi := wide_scale hγ hr (zero_lt_one.trans_le hA) hd'
  linarith only [congrArg (fun z => wideCost G * Z * f w * z) hi]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
