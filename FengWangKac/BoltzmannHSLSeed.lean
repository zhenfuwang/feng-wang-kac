import FengWangKac.BoltzmannHSLDuhamel
import FengWangKac.BoltzmannHSLCore

/-! # Uniform seeding from a single time slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


def seedFactor (K : ℝ) := (7/16) * cost K * ((1/2)*cost K * exp (-K))

theorem seedFactor_pos (hk : 0 ≤ K) : 0 < seedFactor K := by
  have hh := cost_pos hk
  unfold seedFactor; positivity

theorem Window.seed (hu : Window u T C a E) (hT : 1 ≤ T)
    (hB : 1 ≤ B) (hp : Piece f B) (hf : f ≤ᵐ[volume] u (T-1)) :
    ∀ᵐ v : Velocity, seedFactor (4*B+√E) * gain (gain f f) f v ≤ u (T-1/16) v := by
  let K := 4*B + √E
  have hB' : 0 < B := by linarith
  have hk : 0 ≤ K := by unfold K; positivity
  have hh : (2*B+√E)*(T-1/2-(T-1)) ≤ K := by
    unfold K; linarith [sqrt_nonneg E]
  have h₁ := hu.kick (s := T-1) (t := T-1/2) (by linarith) (by linarith) (by linarith)
    hp hp hB'.le hf hf hk hh
  rw [show T-1/2-(T-1) = 1/2 by ring] at h₁
  have h₂ := hu.persist_piece (s := T-1) (t := T-1/2) (by linarith) (by linarith)
    hp hB'.le hf hh (r := T-1/2) ⟨by linarith,le_rfl⟩
  have hA := cost_pos hk
  have h₃ := hu.kick (s := T-1/2) (t := T-1/16) (by linarith) (by linarith) (by linarith)
    ((gain_piece hp hp hB'.le).scale (show 0 ≤ (1/2)*cost K by positivity))
    ((hp.mono (show B ≤ 2*B by linarith)).scale (exp_pos (-K)).le) (by positivity)
    h₁ h₂ hk (by unfold K; linarith [sqrt_nonneg E])
  rw [show T-1/16-(T-1/2) = 7/16 by ring] at h₃
  filter_upwards [h₃] with v hv
  rw [gain_scale,← mul_assoc] at hv
  exact hv

theorem Window.lower_piece (hu : Window u T C a E) (hs : s ∈ Icc 0 T) :
    ∃ f : Velocity → ℝ, Measurable f ∧ KineticBound f E ∧ (∀ v, f v ≤ C) ∧
      f ≤ᵐ[volume] u s := by
  obtain ⟨f,hf,hk,he⟩ := clip_band (hu.kinetic s hs) (hu.slice s)
    hu.decay hu.upper_pos (hu.upper s hs)
  refine ⟨f,hf.measurable,hk,fun v => (hf.upper v).trans ?_,he.le⟩
  rw [bell]
  exact mul_le_of_le_one_right hu.upper_pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hu.decay.le) (sq_nonneg _)))

/-- All macroscopic intervals admit a fixed amount of positivity on a fixed-radius
ball shortly before their endpoint. Only the location of the ball varies. -/
theorem uniform_seed (C E : ℝ) :
    ∃ B ρ m : ℝ, 1 ≤ B ∧ ρ ∈ Ioc (0:ℝ) 1 ∧ m ∈ Ioc (0:ℝ) 1 ∧
      ∀ {u : ℝ → Velocity → ℝ} {T a : ℝ}, Window u T C a E → 1 ≤ T →
        ∃ y₀ : Velocity, ‖y₀‖ ≤ B ∧
          ∀ᵐ v, ‖v-y₀‖ ≤ ρ → m ≤ u (T-1/16) v := by
  obtain ⟨B,δ,hB,hd,hδ,hs⟩ := uniform_dispersion C E
  obtain ⟨c,hc,hw⟩ := uniform_core hB hd hδ
  have hB' : 0 < B := by linarith
  have hk := seedFactor_pos (show 0 ≤ 4*B+√E by positivity)
  refine ⟨B,δ/2,min 1 (seedFactor (4*B+√E)*c),hB,⟨by positivity,by linarith⟩,
    ⟨by positivity,min_le_left _ _⟩,?_⟩
  intro u T a hu ht
  obtain ⟨g,hm,hg,hg',he⟩ := hu.lower_piece (s := T-1) ⟨by linarith,by linarith⟩
  have hf := hs g hm hg hu.upper_pos hg'
  obtain ⟨y₀,hy,hl⟩ := hw _ hf
  have hf' : radialPart g B ≤ᵐ[volume] u (T-1) := by
    filter_upwards [he] with v hv
    exact (indicator_le_self' (s := closedBall (0:Velocity) B)
      (fun _ _ => hg.nonneg _) v).trans hv
  refine ⟨y₀,hy,?_⟩
  filter_upwards [hl,hu.seed ht hB hf.toPiece hf'] with v hv hv' hy'
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (hv hy') hk.le).trans hv')

end HSL
end FengWangKac.Boltzmann
