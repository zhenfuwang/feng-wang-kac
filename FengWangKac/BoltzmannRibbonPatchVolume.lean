import FengWangKac.BoltzmannRibbonPatchPlane

/-! # A volume estimate for slabs by translating a half-ball -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem volume_strip (hr : 0 < r) (R : ℝ) (x : Velocity) (e : Direction) :
    volume.real (closedBall x R ∩ LocalMass.slab x e (2*r)) + volume.real (closedBall x R) ≤
      volume.real (closedBall x (R+6*r)) := by
  let B := closedBall x R
  let C := closedBall x (R+6*r)
  let A := {v : Velocity | ⟪(e:Velocity),v-x⟫_ℝ ≤ 2*r}
  let S₀ := B ∩ LocalMass.slab x e (2*r)
  let z := (6*r) • (e:Velocity)
  let F := fun _ : Velocity => (1:ℝ)
  have hA : MeasurableSet A := measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
  have h₁ : B ⊆ C := closedBall_subset_closedBall (by linarith)
  have h₂ : MeasurableSet S₀ := measurableSet_closedBall.inter (slab_meas _ _ _)
  have h₃ : MeasurableSet (B ∩ A) := measurableSet_closedBall.inter hA
  have h₄ : MeasurableSet (C ∩ A) := measurableSet_closedBall.inter hA
  have hS : Integrable (S₀.indicator F) := (integrable_indicator_iff h₂).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne))
  have hB : Integrable ((B ∩ A).indicator F) := (integrable_indicator_iff h₃).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne))
  have hC : Integrable ((C ∩ A).indicator F) := (integrable_indicator_iff h₄).mpr
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne))
  have hh (v : Velocity) : S₀.indicator F v + (B ∩ A).indicator F (v+z) ≤ (C ∩ A).indicator F v := by
    have hv : ⟪(e:Velocity),(v+z)-x⟫_ℝ = ⟪(e:Velocity),v-x⟫_ℝ + 6*r := by
      rw [add_sub_right_comm,inner_add_right,show z = (6*r) • (e:Velocity) from rfl,
        real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one]
    by_cases h : v+z ∈ B ∩ A
    · have hx : ⟪(e:Velocity),v-x⟫_ℝ + 6*r ≤ 2*r := hv.symm.trans_le h.2
      have h' : v ∉ S₀ := fun h' => by
        have he : |⟪(e:Velocity),v-x⟫_ℝ| ≤ 2*r := h'.2
        linarith only [hx,(abs_le.mp he).1,hr]
      have hw : v ∈ C := by
        have hg := h.1
        rw [show B = closedBall x R from rfl,mem_closedBall,dist_eq_norm] at hg
        have hz : ‖z‖ = 6*r := by simp [z,norm_smul,abs_of_pos hr]
        rw [show C = closedBall x (R+6*r) from rfl,mem_closedBall,dist_eq_norm,
          show v-x = (v+z-x)-z by abel]
        exact (norm_sub_le _ _).trans (add_le_add hg hz.le)
      have hw' : v ∈ C ∩ A := ⟨hw,by change ⟪(e:Velocity),v-x⟫_ℝ ≤ 2*r; linarith⟩
      rw [indicator_of_notMem h',indicator_of_mem h,indicator_of_mem hw',zero_add]
    rw [indicator_of_notMem h,add_zero]
    by_cases h' : v ∈ S₀
    · have he : |⟪(e:Velocity),v-x⟫_ℝ| ≤ 2*r := h'.2
      have hw : v ∈ C ∩ A := ⟨h₁ h'.1,(abs_le.mp he).2⟩
      rw [indicator_of_mem h',indicator_of_mem hw]
    rw [indicator_of_notMem h']
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have h := integral_mono (hS.add (hB.comp_add_right z)) hC hh
  simp only [Pi.add_apply] at h
  rw [integral_add hS (hB.comp_add_right _),integral_add_right_eq_self,
    integral_indicator h₂,integral_indicator h₃,integral_indicator h₄] at h
  simp only [F,setIntegral_const,smul_eq_mul,mul_one] at h
  have h₅ : volume.real (B \ A) ≤ volume.real (C \ A) :=
    measureReal_mono (diff_subset_diff_left h₁) (measure_ne_top_of_subset diff_subset
      measure_closedBall_lt_top.ne)
  have h₆ := measureReal_inter_add_diff (μ := volume) (s := B) hA (by exact measure_closedBall_lt_top.ne)
  have h₇ := measureReal_inter_add_diff (μ := volume) (s := C) hA (by exact measure_closedBall_lt_top.ne)
  change volume.real S₀ + volume.real B ≤ volume.real C
  linarith only [h,h₅,h₆,h₇]

theorem plate_volume (hj : 1 ≤ J) (hr : 0 < r) (x : Velocity) (e : Direction) :
    volume.real (plate x e J r) ≤ (π*4/3*504)*J^2*r^3 := by
  have h := volume_strip hr (2*J*r) x e
  have hj' := one_pos.trans_le hj
  rw [volume_velocity_ball _ (by positivity : 0 ≤ 2*J*r),
    volume_velocity_ball _ (by positivity : 0 ≤ 2*J*r+6*r)] at h
  have h₁ : (2*J+6)^3-(2*J)^3 ≤ 504*J^2 := by nlinarith
  unfold plate
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ π/3*r^3)]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
