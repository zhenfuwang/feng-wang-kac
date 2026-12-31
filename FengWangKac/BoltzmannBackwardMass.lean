import FengWangKac.BoltzmannBackwardMonotone
import FengWangKac.BoltzmannBackwardVolume

/-! # A backward estimate for local mass, valid across singular times -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

theorem average_congr (he : f =ᵐ[volume] g) (ξ : Velocity) (r : ℝ) :
    average f ξ r = average g ξ r := by
  refine integral_congr_ae ?_
  filter_upwards [he] with v hv
  rw [hv]

theorem compare (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (ξ : Velocity) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : s ≤ T) (h : T-s ≤ r^δ) :
    average (u s) ξ r ≤ exp (frequency b γ δ f) * average (u T) ξ r := by
  have hm := propagate hP hb hd hu ha ξ hr hs ht
  rw [average_congr (version_eq hP hs),average_congr (version_eq hP (hs.trans ht))] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ?_)
  · rw [Real.inv_rpow hr.le,mul_right_comm,inv_mul_eq_div]
    exact mul_le_of_le_one_left (frequency_nonneg P δ)
      ((div_le_one (by positivity : 0 < r^δ)).mpr h)
  exact integral_nonneg fun v => mul_nonneg (probe_pos _ _ _).le
    ((hP.density T (hs.trans ht)).nonneg _)

theorem local_estimate (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (ξ : Velocity) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : s ≤ T) (h : T-s ≤ r^δ) (hg : PositiveDensity g)
    (he : u s =ᵐ[volume] g) (hρ : ρ ≤ r) :
    Morrey.mass ξ ρ g ≤ exp 1 * (exp (frequency b γ δ f) * average (u T) ξ r) := by
  have hm := compare hP hb hd hu ha ξ hr hs ht h
  rw [average_congr he] at hm
  exact (mass_le hg hr hρ ξ).trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)

/-- Uniform decay of smoothed ball masses in velocity. -/
def Growth (f : Velocity → ℝ) (m : ℝ) : Prop :=
  ∃ K > (0:ℝ), ∀ ξ r, 0 < r → average f ξ r ≤ K*r^m

theorem growth_of_bounded (hf : Density f) (hM : 0 ≤ M) (hu : ∀ᵐ v, f v ≤ M) :
    Growth f 3 := by
  have hn := Packets.radialMass_nonneg 0
  refine ⟨M * Packets.radialMass 0 + 1,by positivity,fun ξ r hr => ?_⟩
  refine (average_bound hr hf.integrable hM hu ξ).trans ?_
  rw [rpow_ofNat]
  nlinarith only [show 0 ≤ r^3 by positivity]

theorem past_growth (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (hT : Growth (u T) m) :
    ∃ K > (0:ℝ), ∀ {s : ℝ} {g : Velocity → ℝ}, 0 ≤ s → s ≤ T → PositiveDensity g →
      u s =ᵐ[volume] g → ∀ (ξ : Velocity) (r ρ : ℝ), 0 < r → T-s ≤ r^δ → ρ ≤ r →
      Morrey.mass ξ ρ g ≤ K*r^m := by
  obtain ⟨K,hK,h⟩ := hT
  refine ⟨exp 1 * (exp (frequency b γ δ f) * K),by positivity,?_⟩
  intro s g hs ht hg he ξ r ρ hr hp hρ
  refine (local_estimate hP hb hd hu ha ξ hr hs ht hp hg he hρ).trans ?_
  rw [mul_assoc,mul_assoc]
  gcongr
  exact h ξ r hr

end Continuation.Backward
end FengWangKac.Boltzmann
