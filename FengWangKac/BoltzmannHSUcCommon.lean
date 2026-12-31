import FengWangKac.BoltzmannHSUcContact
import FengWangKac.BoltzmannAppendixTilt

/-! # A common angular modulus for all cutoff approximations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {b' : Angular}

structure Below (b' b : Angular) : Prop where
  folded : b'.Folded
  angles : angleMeasure b' ≤ angleMeasure b

theorem Below.self (hb : FirstMoment b) : Below b b := ⟨hb.folded,le_rfl⟩

theorem Below.tilt (hb : b.Folded) (hν : 0 < ν₀) (he : 0 < ε) :
    Below (tilted b (π/2) hν he) b := by
  refine ⟨tilt_folded hb hν he _,?_⟩
  rw [tilted_angles]
  exact regularAngles_le hν he _ _

theorem Below.first (h : Below b' b) (hb : FirstMoment b) : FirstMoment b' :=
  ⟨h.folded,hb.first.mono_measure h.angles⟩

theorem Below.moment (h : Below b' b) (hb : FirstMoment b) :
    ClassicalUpgrade.moment b' ≤ ClassicalUpgrade.moment b :=
  integral_mono_measure h.angles ((angleMeasure_range hb.folded).mono fun _ hs => hs.1.le) hb.first

theorem Below.modulus (h : Below b' b) (hb : FirstMoment b) (hd : 0 ≤ δ) :
    ClassicalUpgrade.modulus b' δ ≤ ClassicalUpgrade.modulus b δ :=
  integral_mono_measure h.angles ((angleMeasure_range hb.folded).mono
    fun _ hs => le_min hs.1.le hd) (hb.integrable hd)

theorem Below.cost (h : Below b' b) (hb : FirstMoment b) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (ha : 0 < a) (γ : ℝ) :
    ClassicalUpgrade.cost b' γ M C a ≤ ClassicalUpgrade.cost b γ M C a := by
  have h₁ := bulk_nonneg γ
  have h₂ := partnerRate_nonneg hC ha γ
  unfold ClassicalUpgrade.cost
  linarith only [mul_le_mul_of_nonneg_left (h.moment hb) (show 0 ≤ 2*M*bulk γ by positivity),
    mul_le_mul_of_nonneg_left (h.moment hb) (show 0 ≤ 4*M*partnerRate C a γ by positivity)]

theorem CauchyAt.reduce (hf : CauchyAt f ε δ) (he : ε ≤ E) (hd : D ≤ δ) : CauchyAt f E D := by
  intro ξ η hξ hη p hp q hq p' hp' q' hq' v
  have hs : Ioc (0:ℝ) D ⊆ Ioc 0 δ := Ioc_subset_Ioc_right hd
  exact (hf ξ η hξ hη p (hs hp) q (hs hq) p' (hs hp') q' (hs hq') v).trans he

theorem Strip.propagate (hu : Strip b' γ u T M C a) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hs : Below b' b) (hR : 1 ≤ R) (hd : δ ∈ Ioc 0 1) (hf : CauchyAt (u 0) B δ)
    (hB : level a R (modulus b δ) ≤ B) (ht : t ∈ Icc 0 T) :
    CauchyAt (u t) (exp (exponent (cost b γ M C a) R*t)*B) δ := by
  have hi := hu.data 0 (left_mem_Icc.mpr hu.time)
  have hK := hs.cost hb hi.ctrl.pos.le hi.nonneg hi.decay γ
  have he : level a R (modulus b' δ) ≤ B :=
    (add_le_add_left (hs.modulus hb hd.1.le) _).trans hB
  intro ξ η hξ hη p hp q hq p' hp' q' hq' v
  exact hu.compare (hs.first hb) hγ hK hR ⟨hd.2,hξ,hη,hp,hq,hp',hq'⟩ he
    (hf ξ η hξ hη p hp q hq p' hp' q' hq') ht v

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
