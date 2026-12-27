import FengWangKac.BoltzmannJetRate

/-! # Forward Euler update for the regularized relative profile -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def forwardStep (ρ : Measure ℝ) (γ a t : ℝ) (h : Velocity → ℝ) (v : Velocity) :=
  h v + t * regularCollision ρ γ a h v

def squareCost (ρ : Measure ℝ) (γ a Λ L : ℝ) :=
  (wordsThrough 3).card * crudeCost ρ γ a Λ L ^ 2

theorem squareCost_nonneg (ρ : Measure ℝ) (γ a Λ L : ℝ) : 0 ≤ squareCost ρ γ a Λ L := by
  unfold squareCost
  positivity

theorem jetEnergy_bound (f : Velocity → ℝ) (v : Velocity)
    (hb : ∀ I : Word, I.length ≤ 3 → |partialD I f v| ≤ C) :
    jetEnergy f v ≤ (wordsThrough 3).card * C^2 := by
  refine (Finset.sum_le_sum (s := wordsThrough 3) (g := fun _ => C^2) ?_).trans_eq ?_
  · intro I hi
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb I (mem_wordsThrough.mp hi)) _
  simp

theorem increment_energy (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (t : ℝ) (v : Velocity) :
    jetEnergy (fun y => f y + t*g y) v =
      jetEnergy f v + t*jetRate f g v + t^2*jetEnergy g v := by
  have hf' : ContDiff ℝ (↑(3:ℕ) : WithTop ℕ∞) f := by simpa using hf
  have hg' : ContDiff ℝ (↑(3:ℕ) : WithTop ℕ∞) g := by simpa using hg
  have ht : ContDiff ℝ (↑(3:ℕ) : WithTop ℕ∞) (fun v => t*g v) := contDiff_const.mul hg'
  unfold jetEnergy jetRate
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [word_add hf' ht (mem_wordsThrough.mp hi),word_scale hg' (mem_wordsThrough.mp hi)]
  ring

def stepLimit (ρ : Measure ℝ) (γ a Λ L : ℝ) :=
  1 / (1 + jetFrequency ρ γ a Λ L + squareCost ρ γ a Λ L)

theorem stepLimit_pos (ρ : Measure ℝ) (γ a : ℝ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) :
    0 < stepLimit ρ γ a Λ L := by
  have := jetFrequency_nonneg ρ γ a hΛ hL
  have := squareCost_nonneg ρ γ a Λ L
  unfold stepLimit
  positivity

theorem stepLimit_bounds (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hs : t ≤ stepLimit ρ γ a Λ L) :
    t*jetFrequency ρ γ a Λ L ≤ 1 ∧ t*squareCost ρ γ a Λ L ≤ 1 := by
  have hf := jetFrequency_nonneg ρ γ a hΛ hL
  have hc := squareCost_nonneg ρ γ a Λ L
  have he := (le_div_iff₀ (show 0 < 1 + jetFrequency ρ γ a Λ L + squareCost ρ γ a Λ L
    by positivity)).mp hs
  constructor <;> nlinarith [mul_nonneg ht hf,mul_nonneg ht hc]

theorem PowerAngles.step_energy (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hγ : VerySoft γ) (hM : MaxwellBounds a Λ) (hc : Cubic h m L)
    (he : ∀ w, jetEnergy h w ≤ R) (ht : 0 ≤ t)
    (hs : t ≤ stepLimit (regularAngles b ν θ ε) γ a Λ L) (v : Velocity) :
    jetEnergy (forwardStep (regularAngles b ν θ ε) γ a t h) v ≤
      R + t*(1+jetCost b ν θ c C γ a m Λ L) := by
  let ρ := regularAngles b ν θ ε
  haveI : IsFiniteMeasure ρ := hb.finite hε.1
  have hf := regularCollision_smooth (ρ := ρ) hγ hM hc
  have hq : jetEnergy (regularCollision ρ γ a h) v ≤ squareCost ρ γ a Λ L :=
    jetEnergy_bound _ _ (fun _ hi => regularCollision_crude ρ hγ hM hc hi v)
  have hd := cubicDissipation_nonneg hc.floor_pos hM.base.temperature h v ρ γ
  have hy := (le_add_of_nonneg_right (div_nonneg hd zero_le_two)).trans
    (hb.jet_estimate hε hγ hM hc he v)
  obtain ⟨h₁,h₂⟩ := stepLimit_bounds hM.base.pos.le hc.pos.le ht hs
  unfold forwardStep
  rw [increment_energy hc.smooth hf]
  change jetEnergy h v + t*jetRate h (regularCollision ρ γ a h) v +
    t^2 * jetEnergy (regularCollision ρ γ a h) v ≤ _
  have hh := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (he v))
  have hk := mul_le_mul_of_nonneg_left h₂ ht
  have hu := mul_le_mul_of_nonneg_left hy ht
  have hw := mul_le_mul_of_nonneg_left hq (sq_nonneg t)
  unfold ρ at *
  linarith only [hh,hk,hu,hw]

end FengWangKac.Boltzmann
