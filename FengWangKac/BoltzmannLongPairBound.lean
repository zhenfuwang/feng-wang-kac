import FengWangKac.BoltzmannLongPairChange

/-! # Absolute collision difference estimates with a Gaussian angular majorant -/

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

def pairedCost (B L C a : ℝ) := 3*B*L*C^2*(1+2/a)*(1+2/(a/2))

theorem radial_linear (hγ : VerySoft γ) (p : Pair) :
    speed p * radialFactor γ (speed p) ≤ pairSize p := by
  have hs := speed_nonneg p
  rcases le_total (speed p) 1 with h|h
  · rw [mul_comm]
    exact (radialFactor_times_speed hγ.1.le hs h).trans (pairSize_one p)
  refine (mul_le_of_le_one_right hs (radialFactor_above hγ h)).trans ?_
  unfold pairSize
  nlinarith [speed_sq p,sq_nonneg (speed p-1)]

theorem paired_decay (ha : 0 < a) (hγ : VerySoft γ) (p : Pair) :
    pairBell a p * √(pairSize p) * (speed p * radialFactor γ (speed p)) ≤
      (1+2/a)*(1+2/(a/2))*pairBell (a/2/2) p := by
  have hs := speed_nonneg p
  have hh := radialFactor_nonneg γ hs
  have hi : √(pairSize p) ≤ pairSize p := by
    exact Real.sqrt_le_left (pairSize_pos p).le |>.mpr (by nlinarith [pairSize_one p])
  have hm : 0 ≤ pairBell a p := (exp_pos _).le
  have ht := (mul_le_mul_of_nonneg_left hi hm).trans (pairBell_size ha p)
  refine (mul_le_mul ht (radial_linear hγ p) (by positivity)
    ((by positivity : 0 ≤ pairBell a p*√(pairSize p)).trans ht)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pairBell_size (half_pos ha) _) (by positivity)

theorem paired_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hB : Curvature ψ B) (p : Pair) (σ : Direction) :
    ‖full b γ (p,σ) * signedChange f ψ (p,σ)‖ ≤
      pairedCost B L C a * pairBell (a/2/2) p * secondWeight b (dot (incoming p) σ) := by
  have hl := hf.logControl.nonneg
  have hk := hB.nonneg
  have hs := speed_nonneg p
  have hw := (full b γ).nonneg (p,σ)
  have hh := b.second_nonneg (incoming p) σ
  have hp : 0 ≤ pairBell a p := (exp_pos _).le
  have h₁ := (density_gap hf p σ).trans
    (mul_le_mul_of_nonneg_left (hf.log_shift p σ) (mul_nonneg (sq_nonneg _) hp))
  have h₂ := change_bound hd hB p σ
  have h₃ := angularEnergy_bound hb (W := full b γ) (fun _ => le_rfl) p σ
  have h₄ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h₃)
  rw [norm_mul,Real.norm_of_nonneg hw,signedChange,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) hw).trans ?_
  let G := 3*B*L*C^2
  have hg : 0 ≤ G := by unfold G; positivity
  have hu := mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ G * (pairBell a p * √(pairSize p)) * speed p)
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (paired_decay hf.bounds.decay hγ p) hg) hh
  unfold pairedCost
  unfold G at hu ht
  linarith only [hu,ht,congrArg (fun x : ℝ =>
    full b γ (p,σ)*C^2*pairBell a p*L*√(pairSize p)*B*speed p*x) (shift_square p σ)]

end LongTime

end FengWangKac.Boltzmann
