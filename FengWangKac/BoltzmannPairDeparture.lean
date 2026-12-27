import FengWangKac.BoltzmannMirrorIntegral

/-! # Subtracting a collision invariant product before Taylor expansion -/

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

variable {g' : Velocity → ℝ}

theorem mirror_departure (he : Equilibrium g') (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    mirrorSum (product f f) p σ = mirrorSum (product (f-g') f) p σ +
      mirrorSum (product g' (f-g')) p σ := by
  have hh (q : Pair) : product f f q = product (f-g') f q +
      product g' (f-g') q + product g' g' q := by
    simp only [product,Pi.sub_apply]
    ring
  simp only [mirrorSum,hh,he p]
  ring

def pairAmplitude (C D A a c : ℝ) := A * (C+D) * localInflation a c^2

theorem GaussianC2.departure (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hd : GaussianC2 (f-g') A a) (he : Equilibrium g') (hc : 0 < c) (hca : c < a)
    (p : Pair) (σ : Direction) :
    |mirrorSum (product f f) p σ| ≤
      pairEnvelope (pairAmplitude C D A a c) c p * speedCost p * (1-dot (incoming p) σ) := by
  rw [mirror_departure he f]
  refine (abs_add_le _ _).trans ((add_le_add (hd.mirror_product hf hc hca p σ)
    (hg.mirror_product hd hc hca p σ)).trans_eq ?_)
  unfold pairEnvelope pairAmplitude
  ring

theorem GaussianC2.pair_generator (hf : GaussianC2 f C a) (hg : GaussianC2 g' D a)
    (hd : GaussianC2 (f-g') A a) (he : Equilibrium g') (hc : 0 < c) (hca : c < a)
    (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W)
    (hi : Integrable (fun σ => W (p,σ)) surface) :
    |W.pair.generator (product f f) p| ≤
      1/2 * (pairEnvelope (pairAmplitude C D A a c) c p * speedCost p *
        (speed p)^γ * b.betaTwo) := by
  have hC := hf.nonneg
  have hD := hg.nonneg
  have hA := hd.nonneg
  have hs := speedCost_nonneg p
  have h := hf.smooth.continuous
  refine pair_mirror_bound hb hw ha hi ?_ ?_ (hf.departure hg hd he hc hca p)
  · unfold product
    fun_prop
  unfold pairEnvelope pairAmplitude
  positivity

theorem excess_of_generator (hf : PositiveDensity f) {d : ℝ}
    (hd : 0 < d) (hl : ∀ v, bell d A v ≤ f v) (hC : 0 ≤ C)
    (he : |W.pair.generator (product f f) p| ≤ pairEnvelope C c p) :
    |excess W f p| ≤ (C/d^2) * exp ((A-c)*energy p) := by
  have hlow : d^2*exp (-A*energy p) ≤ product f f p := by
    rw [sq]
    change pairEnvelope (d*d) A p ≤ _
    rw [← pairEnvelope_product]
    exact mul_le_mul (hl _) (hl _) (mul_nonneg hd.le (exp_pos _).le) (hf.pos _).le
  apply le_of_mul_le_mul_right _ (product_pos hf p)
  have hgen := excess_product hf W p
  rw [← hgen,abs_mul,abs_of_pos (product_pos hf p)] at he
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity)))
  rw [pairEnvelope,mul_mul_mul_comm (C/d^2),div_mul_cancel₀ _ (by positivity),← exp_add]
  exact le_of_eq (by congr 2; ring)

end FengWangKac.Boltzmann
