import FengWangKac.BoltzmannHSEakMinor

/-! # Reflected angular coordinates for the gain geometry -/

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

def median (e σ : Direction) : Velocity := (2:ℝ)⁻¹ • ((e:Velocity)+σ)

theorem median_cont (e : Direction) : Continuous (median e) := by unfold median; fun_prop

theorem median_inner (e σ : Direction) :
    ⟪(e:Velocity),median e σ⟫_ℝ = (1+dot e σ)/2 := by
  rw [median,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,unit_norm,dot]
  ring

theorem median_sq (e σ : Direction) : ‖median e σ‖^2 = (1+dot e σ)/2 := by
  rw [median,norm_smul,mul_pow,norm_add_sq_real,unit_norm,unit_norm,dot]
  norm_num
  ring

theorem median_lower (h : 0 ≤ dot e σ) : (1:ℝ)/2 ≤ ‖median e σ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [median_sq]
  linarith

theorem median_chord (e σ : Direction) :
    ‖median e σ - (e:Velocity)‖ ≤ bend e σ/2 := by
  rw [median,show (2:ℝ)⁻¹ • ((e:Velocity)+σ) - e =
    (2:ℝ)⁻¹ • ((σ:Velocity)-e) by module,norm_smul,norm_sub_rev]
  norm_num
  linarith [show ‖(e:Velocity)-σ‖ ≤ bend e σ from Fisher.Weighted.chord_le_angle _ _]

def origin (x w : Velocity) (σ : Direction) :=
  w + (‖x-w‖ / ‖median (incoming (x,w)) σ‖^2) • median (incoming (x,w)) σ

theorem origin_meas (x w : Velocity) : Measurable (origin x w) := by
  have hm := (median_cont (incoming (x,w))).measurable
  exact measurable_const.add ((measurable_const.div (hm.norm.pow_const (2:ℕ))).smul hm)

theorem origin_plane (h : 0 ≤ dot (incoming (x,w)) σ) :
    ⟪(incoming (x,w):Velocity),origin x w σ - x⟫_ℝ = 0 := by
  let e := incoming (x,w)
  let m := median e σ
  have hu : ‖x-w‖ • (e:Velocity) = x-w := Boltzmann.relative_eq (x,w)
  have hm : ⟪(e:Velocity),m⟫_ℝ = ‖m‖^2 :=
    (median_inner _ _).trans (median_sq _ _).symm
  have hp : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (median_lower h)
  have ht : origin x w σ - x = (‖x-w‖/‖m‖^2) • m - ‖x-w‖ • (e:Velocity) := by
    rw [hu]
    change w + _ • m - x = _
    abel
  change ⟪(e:Velocity),_⟫_ℝ = _
  rw [ht,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hm,
    real_inner_self_eq_norm_sq,unit_norm]
  field_simp
  ring


theorem median_error (e σ : Direction) :
    |1-‖median e σ‖^2| ≤ bend e σ/2 := by
  have he := abs_real_inner_le_norm (e:Velocity) ((e:Velocity)-median e σ)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,unit_norm,one_pow,median_inner,one_mul] at he
  rw [median_sq]
  exact he.trans ((norm_sub_rev _ _).trans_le (median_chord _ _))

theorem origin_gap (h : 0 ≤ dot (incoming (x,w)) σ) :
    ‖origin x w σ-x‖ ≤ 2*‖x-w‖*bend (incoming (x,w)) σ := by
  let e := incoming (x,w)
  let m := median e σ
  have hu : ‖x-w‖ • (e:Velocity) = x-w := Boltzmann.relative_eq (x,w)
  have hm : (1:ℝ)/2 ≤ ‖m‖^2 := by
    unfold m
    rw [median_sq]
    change 0 ≤ dot e σ at h
    linarith
  have hp : 0 < ‖m‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (median_lower h)
  have hb : ‖x-w‖/‖m‖^2 ≤ 2*‖x-w‖ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm (norm_nonneg (x-w))]
  have ht : origin x w σ - x =
      (‖x-w‖/‖m‖^2) • ((m-e)+(1-‖m‖^2) • (e:Velocity)) := by
    rw [show m-e+(1-‖m‖^2) • (e:Velocity) = m-‖m‖^2 • (e:Velocity) by module,
      smul_sub,smul_smul,div_mul_cancel₀ _ (by positivity),hu]
    change w + _ • m - x = _
    abel
  rw [ht,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-w‖/‖m‖^2)]
  refine mul_le_mul hb ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
  rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
  exact (add_le_add (median_chord e σ) (median_error e σ)).trans_eq (add_halves _)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
