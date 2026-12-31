import FengWangKac.BoltzmannHSEpScheme
import FengWangKac.BoltzmannHSUgStrong

/-! # Two angular powers and a moving collision window -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
/-- The small loss in each spatial Hölder exponent. -/
structure Margin (d : ℝ) : Prop where
  pos : 0 < d
  upper : d ≤ 1/8

structure Admits (d ν₀ : ℝ) : Prop extends Margin d where
  lower : 8*d ≤ ν₀
  upper_power : ν₀ + d ≤ 1-d

theorem Margin.holder (hd : Margin d) : 1-d ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hd.upper],by linarith [hd.pos]⟩

theorem Admits.exists_pair (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hν' : ν₁ ∈ Ioo (0:ℝ) 1)
    (hγ : VerySoft γ₀) :
    ∃ d, Admits d ν₀ ∧ Admits d ν₁ ∧ 18*d ≤ 3+γ₀ := by
  let d := min (min (1/8) ((3+γ₀)/18)) (min (min (ν₀/8) (ν₁/8)) (min ((1-ν₀)/2) ((1-ν₁)/2)))
  obtain ⟨h₀,h₁⟩ := hν
  obtain ⟨h₂,h₃⟩ := hν'
  have hp : 0 < d := by
    unfold d
    simp only [lt_min_iff]
    repeat' first | constructor | linarith [hγ.1]
  have ht : d ≤ min (min (1/8) ((3+γ₀)/18))
      (min (min (ν₀/8) (ν₁/8)) (min ((1-ν₀)/2) ((1-ν₁)/2))) := le_rfl
  simp only [le_min_iff] at ht
  obtain ⟨⟨h₄,h₅⟩,⟨h₆,h₇⟩,h₈,h₉⟩ := ht
  exact ⟨d,⟨⟨hp,h₄⟩,by linarith,by linarith⟩,⟨⟨hp,h₄⟩,by linarith,by linarith⟩,
    by linarith⟩

def scale (d Z : ℝ) := Z^(1-2*d)
def width (d Z h : ℝ) := (scale d Z)⁻¹ * h^d
def pulse (d Z s : ℝ) := min 1 ((scale d Z*s)^(1-d))
def tariff (d s : ℝ) := s^2 + s^(1-d)
def stripMass (b : Angular) (d Z h : ℝ) :=
  (angleMeasure b).real (band (width d Z h))

theorem scale_pos (hZ : 0 < Z) (d : ℝ) : 0 < scale d Z :=
  Real.rpow_pos_of_pos hZ _

theorem width_pos (hZ : 0 < Z) (hh : 0 < h) (d : ℝ) : 0 < width d Z h :=
  mul_pos (inv_pos.mpr (scale_pos hZ _)) (Real.rpow_pos_of_pos hh _)

theorem pulse_range (hZ : 0 < Z) (hs : FoldAngle s) (d : ℝ) :
    pulse d Z s ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min one_pos (Real.rpow_pos_of_pos (mul_pos (scale_pos hZ _) hs.1) _),min_le_left _ _⟩

theorem pulse_upper (hd : Admits d ν₀) (hZ : 0 < Z) (hs : FoldAngle s) :
    pulse d Z s ≤ (scale d Z)^(ν₀+d)*s^(ν₀+d) := by
  have ht := mul_pos (scale_pos hZ d) hs.1
  rw [← Real.mul_rpow (scale_pos hZ d).le hs.1.le]
  rcases le_total (scale d Z*s) 1 with h|h
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht h hd.upper_power)
  exact (min_le_left _ _).trans (Real.one_le_rpow h (by linarith [hd.pos,hd.lower]))

theorem tariff_nonneg (d : ℝ) (hs : FoldAngle s) : 0 ≤ tariff d s :=
  add_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _)

theorem tariff_int (hb : PowerAngles b β ν₀ (π/2) l D) (hd : Admits d ν₀) :
    Integrable (tariff d) (angleMeasure b) := by
  have h₂ : Integrable (fun s => s^2) (angleMeasure b) := by
    simpa only [Real.rpow_two] using hb.moment hb.exponent.2
  exact h₂.add (hb.moment (show ν₀ < 1-d by linarith [hd.pos,hd.upper_power]))

theorem pulse_int (hb : PowerAngles b β ν₀ (π/2) l D) (hd : Admits d ν₀) (hZ : 0 < Z) :
    Integrable (pulse d Z) (angleMeasure b) ∧
    (∫ s, pulse d Z s ∂angleMeasure b) ≤
      (scale d Z)^(ν₀+d) * ∫ s, s^(ν₀+d) ∂angleMeasure b := by
  have hi := (hb.moment (lt_add_of_pos_right ν₀ hd.pos)).const_mul ((scale d Z)^(ν₀+d))
  have hm : Measurable (pulse d Z) := by unfold pulse; fun_prop
  have hj := hi.mono' hm.aestronglyMeasurable ((angleMeasure_range hb.folded).mono
    (fun s hs => by
      rw [Real.norm_of_nonneg (pulse_range hZ hs d).1.le]
      exact pulse_upper hd hZ hs))
  refine ⟨hj,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hj hi ((angleMeasure_range hb.folded).mono fun _ hs =>
    pulse_upper hd hZ hs)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
