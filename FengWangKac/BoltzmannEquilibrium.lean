import FengWangKac.BoltzmannSectorRate

/-! # Collision equilibria and the sign of the entropy production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

def Equilibrium (g : Velocity → ℝ) : Prop :=
  ∀ p σ, product g g (outgoing p σ) = product g g p

theorem shifted_energy (p : Pair) (σ : Direction) (w : Velocity) :
    ‖(outgoing p σ).1 - w‖^2 + ‖(outgoing p σ).2 - w‖^2 =
    ‖p.1 - w‖^2 + ‖p.2 - w‖^2 := by
  have he := energy_outgoing p σ
  have hm := congrArg (fun z => ⟪z,w⟫_ℝ) (momentum p σ)
  simp only [inner_add_left] at hm
  simp only [norm_sub_sq_real]
  unfold energy at he
  linarith only [he,hm]

theorem shifted_equilibrium (C a : ℝ) (w : Velocity) :
    Equilibrium (fun v => bell C a (v-w)) := by
  intro p σ
  simp only [product,bell]
  rw [mul_mul_mul_comm,mul_mul_mul_comm C _ C,← Real.exp_add,← Real.exp_add,
    ← mul_add,← mul_add,shifted_energy]

namespace Equilibrium

theorem ratio (he : Equilibrium g) (hg : PositiveDensity g) (z : Event) :
    gainRatio g z = 1 := by
  rw [gainRatio,after,he z.1 z.2]
  exact div_self (product_pos hg _).ne'

theorem collision (he : Equilibrium g) (W : Rate) (v : Velocity) : Q W g g v = 0 := by
  simp only [Q,Jump.generator,Jump.move,Rate.pair_target,after,he _ _,sub_self,mul_zero,
    integral_zero]

theorem solves (he : Equilibrium g) (W : Rate) (T : ℝ) :
    SolvesCutoff W (fun _ => g) T := by
  filter_upwards with v t _
  simp [he.collision]

theorem centered_zero (he : Equilibrium g) (hg : PositiveDensity g) (W : Rate) (p : Pair) :
    centered W g p = 0 := by
  simp [centered,projection,excess,he.ratio hg]

theorem production_eq (he : Equilibrium g) (hg : PositiveDensity g) (hn : 2 ≤ n)
    (hs : ExchangeableDensity F) (hi : FiniteProduction W F g k) :
    production W F g k = -dissipation W F g := by
  rw [entropy_identity hn hg hs hi]
  simp [pairAverage,pairs,he.centered_zero hg]

theorem production_nonpos (he : Equilibrium g) (hg : PositiveDensity g) (hn : 2 ≤ n)
    (hs : ExchangeableDensity F) (hi : FiniteProduction W F g k)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) : production W F g k ≤ 0 := by
  rw [he.production_eq hg hn hs hi]
  exact neg_nonpos.mpr (dissipation_nonneg hi hg hp hn)

end Equilibrium
end FengWangKac.Boltzmann
