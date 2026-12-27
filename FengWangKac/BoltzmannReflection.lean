import FengWangKac.BoltzmannAngular

/-!
# Pairing opposite azimuths at fixed scattering angle

Reflection through the incoming line fixes the scattering cosine.
The transverse parts of the displacements cancel exactly.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}


def axial (σ : Direction) : Orthogonal :=
  (Submodule.span ℝ {(σ : Velocity)}).reflection

def mirror (σ : Direction) := turn (axial σ)

theorem mirror_preserving (σ : Direction) : MeasurePreserving (mirror σ) surface surface :=
  turn_preserving _

theorem mirror_vec (σ τ : Direction) :
    (mirror σ τ : Velocity) = (2 * dot σ τ) • (σ : Velocity) - (τ : Velocity) := by
  change axial σ τ = _
  rw [axial,Submodule.reflection_singleton_apply,unit_norm]
  simp only [dot,RCLike.ofReal_one,one_pow,div_one,mul_smul,two_smul]

@[simp] theorem dot_mirror (σ τ : Direction) : dot σ (mirror σ τ) = dot σ τ := by
  unfold dot
  rw [mirror_vec,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm]
  unfold dot
  ring

theorem dot_le (σ τ : Direction) : dot σ τ ≤ 1 := (le_abs_self _).trans (abs_dot _ _)

theorem gap_le_second (h : 0 ≤ dot σ τ) : 1 - dot σ τ ≤ 1 - dot σ τ ^ 2 :=
  sub_le_sub_left (pow_le_of_le_one h (dot_le _ _) (by decide)) _

def shift (p : Pair) (σ : Direction) :=
  (speed p / 2) • ((σ : Velocity) - (incoming p : Velocity))

theorem outgoing_shift (p : Pair) (σ : Direction) :
    outgoing p σ = (p.1 + shift p σ,p.2 - shift p σ) := by
  have h := outgoing_incoming p
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  unfold outgoing assemble at h₁ h₂ ⊢
  unfold shift
  dsimp only at h₁ h₂
  apply Prod.ext <;> dsimp only
  · change center p + _ = _
    conv_rhs => lhs; rw [← h₁]
    module
  change center p - _ = _
  conv_rhs => lhs; rw [← h₂]
  module

theorem shift_square (p : Pair) (σ : Direction) :
    ‖shift p σ‖^2 = (speed p)^2 / 2 * (1 - dot (incoming p) σ) := by
  rw [shift,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,unit_norm,
    unit_norm,real_inner_comm]
  unfold dot
  ring

theorem shift_sum (p : Pair) (σ : Direction) :
    shift p σ + shift p (mirror (incoming p) σ) =
      (speed p * (dot (incoming p) σ - 1)) • (incoming p : Velocity) := by
  rw [shift,shift,mirror_vec]
  module

theorem shift_sum_norm (p : Pair) (σ : Direction) :
    ‖shift p σ + shift p (mirror (incoming p) σ)‖ =
      speed p * (1 - dot (incoming p) σ) := by
  rw [shift_sum,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (speed_nonneg p),abs_of_nonpos (sub_nonpos.mpr (dot_le _ _)),neg_sub]

end FengWangKac.Boltzmann
