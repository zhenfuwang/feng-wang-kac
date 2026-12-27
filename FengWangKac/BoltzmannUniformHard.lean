import FengWangKac.BoltzmannSwitchTime
import FengWangKac.BoltzmannRelaxation
import FengWangKac.BoltzmannHardPotential

/-! # Uniform estimates at speed exponent one under the continuum relaxation hypotheses -/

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

structure GlobalReference (W : Rate) (u : ℝ → Velocity → ℝ) (c C a A : ℝ) : Prop where
  curve : ∀ T, 0 ≤ T → GaussianCurve u T c C a A
  equation : ∀ T, 0 ≤ T → SolvesCutoff W u T

structure SphereRates (s K M r : ℝ) (X : ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop where
  entropy : ∀ t, 0 ≤ t → EntropyPair (X t) (tensorDensity (u t))
  finite : ∀ t, 0 ≤ t → normalizedEntropy (X t) (tensorDensity (u t)) ≤
    K * (n:ℝ)^(-kappa s) * exp (K*t*√(log n))
  pointwise : ∀ t, 0 ≤ t → normalizedEntropy (X t) (tensorDensity (u t)) ≤
    M * exp (-r*√(log n))
  uniform : sSup ((fun t => normalizedEntropy (X t) (tensorDensity (u t))) '' Ici 0) ≤
    M * exp (-r*√(log n))

theorem GlobalReference.initial_bounds (hu : GlobalReference W u c C a A) :
    TwoGaussians (u 0) c C a A :=
  (hu.curve 0 le_rfl).bounds 0 ⟨le_rfl,le_rfl⟩

theorem LocalSolution.uniform_hard (hX : LocalSolution (full b 1) (u 0) C a X)
    (hu : GlobalReference (full b 1) u c C a A) (hr : ExponentialRelaxation u g d M l L D δ)
    (hb : b.Cutoff) (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) :
    let K := hardConstant b 1 c C a A s
    let P := relaxationFactor c C a A d M l L D
    SphereRates s K (P*K+P) (sphereDecay s K δ) X u := by
  intro K P
  let H := fun t => normalizedEntropy (X t) (tensorDensity (u t))
  have hK : 0 < K := hu.initial_bounds.hardConstant_pos hb 1 s
  have hP : 1 ≤ P := hr.factor_one hu.initial_bounds
  have hh (t : ℝ) (ht : 0 ≤ t) := (hu.curve t ht).hard_estimate (hu.equation t ht) hb
    zero_lt_one le_rfl hn hs hs' ha hX (right_mem_Icc.mpr ht)
  have hf (t : ℝ) (ht : 0 ≤ t) : H t ≤ K * (n:ℝ)^(-kappa s) * exp (K*t*√(log n)) := by
    rw [sqrt_eq_rpow]
    exact (hh t ht).2
  have hl (r t : ℝ) (hr' : 0 ≤ r) (hrt : r ≤ t) :
      H t ≤ P*H r + P*exp (-(δ/2)*r) :=
    hX.relaxation (hu.curve t (hr'.trans hrt)) hr (hard_local hb zero_lt_one)
      hn hr' hrt le_rfl
  have hw (t : ℝ) (ht : 0 ≤ t) := uniform_switch hn hs hs' hK hP hf hl ht
  refine ⟨fun t ht => (hh t ht).1,hf,hw,csSup_le ⟨_,0,left_mem_Ici,rfl⟩ ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hw t ht

end FengWangKac.Boltzmann
