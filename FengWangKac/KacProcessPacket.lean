import FengWangKac.KacBoundedUniqueness

/-! # Finite particle laws dominated by a stationary radial density -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

/-- Conditioning on a past event leaves a finite sublaw. Its mass can be zero. -/
structure Packet (W : RadialWeight N) (f : Configuration N → ℝ) : Prop where
  int : Integrable f
  pos : ∀ᵐ V ∂volume, 0 ≤ f V
  bound : f ≤ᵐ[volume] W.density

def stretch (W : RadialWeight N) (hc : 0 < c) : RadialWeight N :=
  ⟨fun s => c * W.w s,contDiff_const.mul W.smooth,
    fun s hs => mul_pos hc (W.positive s hs),W.integrable.const_mul c⟩

namespace Packet

theorem law_le (hf : Packet W f) : law f ≤ W.law :=
  withDensity_mono (hf.bound.mono fun _ hv => ENNReal.ofReal_le_ofReal hv)

theorem smul (hf : Packet W f) (hc : 0 < c) :
    Packet (stretch W hc) (fun V => c * f V) :=
  ⟨hf.int.const_mul _,hf.pos.mono fun _ hv => mul_nonneg hc.le hv,
    hf.bound.mono fun _ hv => mul_le_mul_of_nonneg_left hv hc.le⟩

theorem add (hf : Packet W f) (hg : Packet W g) :
    Packet (stretch W zero_lt_two) (f+g) := by
  refine ⟨hf.int.add hg.int,?_,?_⟩
  · filter_upwards [hf.pos,hg.pos] with V hv hw using add_nonneg hv hw
  · filter_upwards [hf.bound,hg.bound] with V hv hw
    change f V + g V ≤ 2 * W.density V
    rw [two_mul]
    exact add_le_add hv hw

theorem integrate (hf : Packet W f) (h : Integrable φ W.law) :
    Integrable (fun V => φ V * f V) := by
  simpa only [smul_eq_mul,mul_comm] using
    integrable_law hf.int hf.pos (h.mono_measure hf.law_le)

theorem total (hf : Packet W f) : (law f).real univ = ∫ V, f V := by
  simpa using integral_law hf.int hf.pos (fun _ => 1)

theorem zero (hf : Packet W f) (h : (∫ V, f V) = 0) : f =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hf.pos hf.int).mp h

end Packet

end FengWangKac.KacProcess
