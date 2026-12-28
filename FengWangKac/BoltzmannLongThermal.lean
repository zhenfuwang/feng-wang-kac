import FengWangKac.BoltzmannLongInvariants
import FengWangKac.BoltzmannPacketThermal

/-! # The Maxwellian determined by a logarithmically controlled initial density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def bulk (f : Velocity → ℝ) := ∫ v, f v • v

def kinetic (f : Velocity → ℝ) := ∫ v, ‖v‖^2 * f v

def heat (f : Velocity → ℝ) := (kinetic f - ‖bulk f‖^2)/3

def equilibriumDensity (f : Velocity → ℝ) := thermal (heat f) (bulk f)

theorem totals (hf : LogSlice f c C a A L) :
    Packets.Totals f 1 (bulk f) (kinetic f) :=
  ⟨hf.density.integrable,energy_int hf.density hf.bounds,hf.density.mass,rfl,rfl⟩

theorem totals_project (h : Packets.Totals f 1 w B) (z : Velocity) :
    (∫ v, ⟪v,z⟫_ℝ * f v) = ⟪w,z⟫_ℝ := by
  have he (v : Velocity) : ⟪v,z⟫_ℝ * f v = ⟪z,f v • v⟫_ℝ := by
    rw [real_inner_smul_right,real_inner_comm z v,mul_comm]
  simp_rw [he]
  rw [integral_inner h.firstInt,h.momentum,real_inner_comm]

theorem heat_pos (hf : LogSlice f c C a A L) : 0 < heat f := by
  let w := bulk f
  let G := fun v : Velocity => ‖v-w‖^2 * f v
  have he : G = fun v => (‖v‖^2*f v - 2*(⟪v,w⟫_ℝ*f v)) + f v*‖w‖^2 := by
    funext v
    unfold G
    rw [norm_sub_sq_real]
    ring
  have h₁ := energy_int hf.density hf.bounds
  have h₂ := (momentum_int hf.density hf.bounds w).const_mul 2
  have h₃ := hf.density.integrable.mul_const (‖w‖^2)
  have hi : Integrable G := by
    rw [he]
    exact (h₁.sub h₂).add h₃
  obtain ⟨v,hv⟩ := exists_ne w
  have hp : 0 < ∫ z, G z := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := v)
      ((continuous_id.sub continuous_const).norm.pow 2 |>.mul hf.continuous) hi
      (fun z => mul_nonneg (sq_nonneg _) (hf.density.pos z).le) ?_
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)))
      (hf.density.pos v).ne'
  rw [he,integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂,integral_const_mul,
    totals_project (totals hf) w,integral_mul_const,hf.density.mass] at hp
  unfold w at hp
  rw [real_inner_self_eq_norm_sq] at hp
  unfold heat kinetic
  linarith

theorem matching_totals (hf : LogSlice f c C a A L) :
    SameMoments f (equilibriumDensity f) := by
  have ht := Packets.thermal_totals (heat_pos hf) (bulk f)
  refine ⟨hf.density.mass.trans ht.mass.symm,fun w =>
    (totals_project (totals hf) w).trans (totals_project ht w).symm,?_⟩
  rw [equilibriumDensity,ht.energy]
  unfold heat kinetic
  ring

end LongTime

end FengWangKac.Boltzmann
