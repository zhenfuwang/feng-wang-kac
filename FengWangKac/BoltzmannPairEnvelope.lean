import FengWangKac.BoltzmannProductTaylor
import FengWangKac.BoltzmannReflection
import FengWangKac.BoltzmannEnergyRate

/-! # Energy envelopes for products and reflected pair increments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable {g' : Velocity → ℝ} {H : Pair → ℝ}

def pairEnvelope (C a : ℝ) (p : Pair) := C*exp (-a*energy p)

def mirrorSum (H : Pair → ℝ) (p : Pair) (σ : Direction) :=
  H (outgoing p σ) - H p + (H (outgoing p (mirror (incoming p) σ)) - H p)

def speedCost (p : Pair) := 2*speed p + 3*speed p^2

theorem speedCost_nonneg (p : Pair) : 0 ≤ speedCost p := by
  have hs := speed_nonneg p
  unfold speedCost
  positivity

theorem speedCost_energy (p : Pair) : speedCost p ≤ 1+8*energy p := by
  unfold speedCost
  linarith only [speed_sq p,sq_nonneg (speed p-1)]

theorem pairEnvelope_product (C D a : ℝ) (p : Pair) :
    bell C a p.1 * bell D a p.2 = pairEnvelope (C*D) a p := by
  rw [bell,bell,pairEnvelope,energy,mul_mul_mul_comm,← exp_add,mul_add]

theorem GaussianC2.pair_bound (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hc : 0 < c) (hca : c < a) (p : Pair) :
    |product f g' p| ≤ pairEnvelope (C*D*localInflation a c^2) c p := by
  rw [product,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,
    show C*D*localInflation a c^2 = (C*localInflation a c)*(D*localInflation a c) by ring,
    ← pairEnvelope_product]
  have he := (hf.value p.1).trans
    (local_bell hf.nonneg hc hca (Metric.mem_closedBall_self zero_le_one))
  exact mul_le_mul he ((hg.value p.2).trans
    (local_bell hg.nonneg hc hca (Metric.mem_closedBall_self zero_le_one)))
    (norm_nonneg _) ((norm_nonneg _).trans he)

theorem mirrorSum_crude (h : ∀ p, |H p| ≤ pairEnvelope C c p) (p : Pair) (σ : Direction) :
    |mirrorSum H p σ| ≤ pairEnvelope C c p * 4 := by
  have hu (ω : Direction) : |H (outgoing p ω) - H p| ≤ pairEnvelope C c p + pairEnvelope C c p := by
    have he := h (outgoing p ω)
    rw [pairEnvelope,energy_outgoing] at he
    exact (abs_sub _ _).trans (add_le_add he (h p))
  refine (abs_add_le _ _).trans ((add_le_add (hu σ) (hu _)).trans_eq ?_)
  ring

theorem mirrorSum_product (f g : Velocity → ℝ) (p : Pair) (σ : Direction) :
    mirrorSum (product f g) p σ = pairIncrement f g p (shift p σ) +
      pairIncrement f g p (shift p (mirror (incoming p) σ)) := by
  rw [mirrorSum,outgoing_shift,outgoing_shift]
  rfl

theorem GaussianC2.mirror_product (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hc : 0 < c) (hca : c < a) (p : Pair) (σ : Direction) :
    |mirrorSum (product f g') p σ| ≤
      pairEnvelope (C*D*localInflation a c^2) c p * (speedCost p * (1-dot (incoming p) σ)) := by
  have hh := hf.pair_bound hg hc hca
  have he : ‖shift p (mirror (incoming p) σ)‖^2 = ‖shift p σ‖^2 := by
    rw [shift_square,dot_mirror,shift_square]
  rcases le_total ‖shift p σ‖ 1 with h|h
  · have h' : ‖shift p (mirror (incoming p) σ)‖ ≤ 1 := by nlinarith [norm_nonneg (shift p σ)]
    rw [mirrorSum_product]
    refine (pair_taylor_sum (p := p) (hf.local_taylor hc hca p.1) (hg.local_taylor hc hca p.2)
      h h').trans_eq ?_
    rw [pairEnvelope_product,shift_sum_norm,he,shift_square,speedCost]
    unfold pairEnvelope
    ring
  refine (mirrorSum_crude hh p σ).trans (mul_le_mul_of_nonneg_left ?_
    ((abs_nonneg _).trans (hh p)))
  have hh' := one_le_pow₀ (n := 2) h
  rw [shift_square] at hh'
  unfold speedCost
  linarith only [hh',mul_nonneg (speed_nonneg p) (sub_nonneg.mpr (dot_le (incoming p) σ))]

end FengWangKac.Boltzmann
