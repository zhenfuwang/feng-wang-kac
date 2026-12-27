import FengWangKac.BoltzmannMaxwellWeight

/-! # Choice of a product weight when the subgaussian variance is below half the temperature -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}

structure MaxwellParameters (a τ B' δ r : ℝ) : Prop where
  temperature : 0 < a
  variance : 0 ≤ τ
  larger : a+τ < B'
  weight : 0 < δ
  gap : 1/(2*a)-1/(2*B') < δ
  power : 2 < r
  moment : 2*(a+τ)*(r*δ) < 1

theorem maxwell_parameters (ha : 0 < a) (ht : 0 ≤ τ) (hs : τ < a/2) :
    ∃ B' δ r, MaxwellParameters a τ B' δ r := by
  obtain ⟨U,hu,hu'⟩ := exists_between (show a+τ < 3*a/2 by linarith)
  have hb : 0 < a+τ := by positivity
  have hv := hb.trans hu
  have hw : 1/(2*a)-1/(2*U) < 1/(4*U) := by
    field_simp
    linarith
  obtain ⟨d,hd,hd'⟩ := exists_between hw
  have hd0 : 0 < d := lt_trans (sub_pos.mpr (one_div_lt_one_div_of_lt
    (by positivity) (by linarith : 2*a < 2*U))) hd
  have he : 2 < 1/(2*(a+τ)*d) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4*U)).mp hd'
    nlinarith [mul_lt_mul_of_pos_right hu hd0]
  obtain ⟨p,hp,hp'⟩ := exists_between he
  refine ⟨U,d,p,ha,ht,hu,hd0,hd,hp,?_⟩
  rw [lt_div_iff₀ (by positivity)] at hp'
  exact (by ring : 2*(a+τ)*(p*d) = p*(2*(a+τ)*d)).trans_lt hp'

theorem MaxwellParameters.weights (h : MaxwellParameters a τ B' δ r)
    (hi : Integrable F) (hj : SubsetMoments F (a+τ)) [SFinite μ] (hl : LaplaceBound μ (a+τ)) :
    let g := energyWeight δ
    let M := gaussianFactor (a+τ) (r*δ)
    PowerWeight μ g r M ∧ Joint (ParticleFisher.law F) g r M :=
  ⟨hl.weight h.weight h.power h.moment,hj.joint hi h.weight h.power h.moment⟩

end FengWangKac.Boltzmann
