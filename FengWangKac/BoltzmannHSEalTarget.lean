import FengWangKac.BoltzmannHSEalMedian

/-! # Inverse images of a small velocity ball in reflected coordinates -/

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

def Target (x w v : Velocity) (r : ℝ) (σ : Direction) : Prop :=
  ‖speed (v,w) • median (incoming (x,w)) σ -
    ‖x-w‖ • (incoming (v,w):Velocity)‖ ≤ 2*r

theorem median_output (v w : Velocity) (σ : Direction) :
    (outgoing (v,w) σ).1 = w + speed (v,w) • median (incoming (v,w)) σ := by
  rw [median,smul_comm,smul_add,Boltzmann.relative_eq]
  unfold outgoing assemble Boltzmann.center relative
  dsimp only
  module

theorem target_iff {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity)) :
    Target x w v r σ ↔ ‖(outgoing (v,w) (turn U σ)).1-x‖ ≤ 2*r := by
  have ht : U (median (incoming (x,w)) σ) = median (incoming (v,w)) (turn U σ) := by
    rw [median,median,map_smul,map_add,hU]
    rfl
  have he : ‖x-w‖ • (incoming (x,w):Velocity) = x-w := Boltzmann.relative_eq (x,w)
  rw [Target,← U.norm_map,map_sub,map_smul,map_smul,ht,hV,he,median_output,
    show ∀ z : Velocity, z-(x-w) = w+z-x by intro; abel]

theorem Target.ratio (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hr : 0 < r) (hd : 8*r ≤ ‖x-w‖) :
    speed (v,w) ∈ Icc (‖x-w‖/4) (5*‖x-w‖) := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  exact far_speed hr hd ((dot_turn U hU σ).symm ▸ ha) ((target_iff hU hV).mp ht)

theorem median_bound (hs : 0 ≤ s) (hd : 0 ≤ d) (hm : 1/2 ≤ ‖y‖)
    (h : ‖s • y - d • (e:Velocity)‖ ≤ 2*r) :
    ‖s • (e:Velocity) - (d/‖y‖^2) • y‖ ≤ 12*r := by
  have hp : 0 < ‖y‖ := by linarith
  have hz := (abs_norm_sub_norm_le _ _).trans h
  rw [norm_smul,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg hs,
    Real.norm_of_nonneg hd] at hz
  have hv : ‖(d/‖y‖) • y - s • y‖ ≤ 2*r := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm,
      ← abs_of_nonneg hp.le,← abs_mul,sub_mul,abs_of_nonneg hp.le,div_mul_cancel₀ _ hp.ne']
    exact hz
  have hw : ‖(d/‖y‖) • y-d • (e:Velocity)‖ ≤ 4*r :=
    (norm_sub_le_norm_sub_add_norm_sub _ (s • y) _).trans ((add_le_add hv h).trans_eq (by ring))
  have hx : ‖y‖ • (s • (e:Velocity) - (d/‖y‖^2) • y) =
      (s*‖y‖-d) • (e:Velocity) + (d • (e:Velocity)-(d/‖y‖) • y) := by
    rw [smul_sub,smul_smul,smul_smul,show ‖y‖*(d/‖y‖^2)=d/‖y‖ by field_simp]
    module
  have hh : ‖‖y‖ • (s • (e:Velocity) - (d/‖y‖^2) • y)‖ ≤ 6*r := by
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,unit_norm,Real.norm_eq_abs,mul_one,norm_sub_rev]
    linarith
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hm
    (norm_nonneg (s • (e:Velocity) - (d/‖y‖^2) • y))]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
