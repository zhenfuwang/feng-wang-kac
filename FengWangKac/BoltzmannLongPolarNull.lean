import FengWangKac.BoltzmannLongLatitude

/-! # Absolute continuity of the polar angle distribution on the sphere -/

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

theorem shift_null (hv : transverse v pole ≠ 0) {S : Set ℝ} (hs : volume S = 0) :
    ∀ᵐ t : ℝ ∂volume, shiftAngle v t ∉ S := by
  let I := S ∩ {s | sin s ≠ 0}
  let g := fun s : ℝ => ‖transverse v pole‖ * cos s / sin s - projected v pole
  have hd : DifferentiableOn ℝ g I := by
    intro s h
    have hs' : sin s ≠ 0 := h.2
    apply DifferentiableAt.differentiableWithinAt
    unfold g
    fun_prop (disch := assumption)
  have hi := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null inter_subset_left hs)
  rw [ae_iff]
  refine measure_mono_null ?_ hi
  intro t ht
  obtain ⟨hp,he⟩ := shift_recover hv t
  exact ⟨shiftAngle v t,⟨not_not.mp ht,hp.ne'⟩,he⟩

theorem polar_null {S : Set ℝ} (hm : MeasurableSet S) (hs : volume S = 0) :
    ∀ᵐ v : Velocity ∂volume, polarAngle v ∉ S := by
  have ha : MeasurableSet {p : Velocity × ℝ | shiftAngle p.1 p.2 ∉ S} :=
    (measurable_polarAngle.comp
      ((measurable_snd.smul measurable_const).add measurable_fst)) hm.compl
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ᵐ v : Velocity ∂volume, shiftAngle v t ∉ S :=
    (Measure.ae_ae_comm ha).mp (off_axis.mono fun _ hv => shift_null hv hs)
  obtain ⟨t,ht⟩ := hh.exists
  have hp := (measurePreserving_add_left volume (t • (pole : Velocity))).map_eq
  exact hp ▸ ((ae_map_iff (measurable_const.add measurable_id).aemeasurable
    (measurable_polarAngle hm.compl)).mpr ht :
      ∀ᵐ v ∂volume.map (fun v => t • (pole : Velocity) + v), polarAngle v ∉ S)

theorem angle_null {S : Set ℝ} (hm : MeasurableSet S) (hs : volume S = 0) :
    ∀ᵐ σ ∂surface, arccos (dot pole σ) ∉ S := by
  haveI : NeZero radial := ⟨fun h => by
    have he := polar_preserving.map_eq
    rw [h,Measure.prod_zero,Measure.map_zero] at he
    exact NeZero.ne (volume : Measure Velocity) he.symm⟩
  have hh := polar_preserving.quasiMeasurePreserving.ae (polar_null hm hs)
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with σ hσ
  obtain ⟨r,hr⟩ := hσ.exists
  have hp := r.property
  change 0 < (r:ℝ) at hp
  change polarAngle ((r:ℝ) • (σ:Velocity)) ∉ S at hr
  rwa [polarAngle,projected,real_inner_smul_left,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg hp.le,mul_div_cancel_left₀ _ hp.ne',real_inner_comm] at hr

end LongTime

end FengWangKac.Boltzmann
