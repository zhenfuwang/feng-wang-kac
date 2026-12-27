import FengWangKac.BoltzmannGainLaplace
import FengWangKac.BoltzmannMixture

/-! # Wild's expansion for cutoff Maxwell molecules and propagation of the initial Laplace bound -/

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
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {ι : Type*} {d : ι → ℝ} {m : ι → Measure Velocity}

def uniformCoeff (n : ℕ) (_ : Fin (n+1)) := ((n:ℝ)+1)⁻¹

theorem uniformCoeff_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ uniformCoeff n i := by
  unfold uniformCoeff
  positivity

theorem uniformCoeff_sum (n : ℕ) : HasSum (uniformCoeff n) 1 := by
  convert hasSum_fintype (uniformCoeff n) using 1
  simp [uniformCoeff,mul_inv_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)]

def wildTerm (b : Angular) (μ : Measure Velocity) : ℕ → Measure Velocity
  | 0 => μ
  | n+1 => mixture (uniformCoeff n) fun i =>
      gainLaw b (wildTerm b μ i.val) (wildTerm b μ (n-i.val))
termination_by n => n
decreasing_by all_goals omega

theorem wildTerm_induction (b : Angular) {H : Measure Velocity → Prop}
    (h0 : H μ) (h : ∀ μ ν, H μ → H ν → H (gainLaw b μ ν))
    (ha : ∀ n (m : Fin (n+1) → Measure Velocity), (∀ i, H (m i)) →
      H (mixture (uniformCoeff n) m)) (n : ℕ) : H (wildTerm b μ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [wildTerm]
    | succ n =>
      rw [wildTerm]
      exact ha n _ fun i => h _ _ (ih i.val i.isLt) (ih (n-i.val) (by omega))

theorem wildTerm_prob [IsProbabilityMeasure μ] (hb : b.Cutoff) (n : ℕ) :
    IsProbabilityMeasure (wildTerm b μ n) :=
  wildTerm_induction b (H := IsProbabilityMeasure) inferInstance
    (fun _ _ _ _ => gainLaw_prob hb)
    (fun n _ => mixture_prob (uniformCoeff_nonneg n) (uniformCoeff_sum n)) n

theorem LaplaceBound.wildTerm [IsProbabilityMeasure μ] (hμ : LaplaceBound μ B) (hb : b.Cutoff)
    (n : ℕ) : LaplaceBound (Boltzmann.wildTerm b μ n) B := by
  refine (wildTerm_induction b (H := fun ν => IsProbabilityMeasure ν ∧ LaplaceBound ν B)
    ⟨inferInstance,hμ⟩ ?_ ?_ n).2
  · rintro ν ρ ⟨hν,hν'⟩ ⟨hρ,hρ'⟩
    exact ⟨gainLaw_prob hb,hν'.gain hρ' hb⟩
  intro k m hm
  exact ⟨mixture_prob (uniformCoeff_nonneg k) (uniformCoeff_sum k) (fun i => (hm i).1),
    LaplaceBound.mixture (uniformCoeff_nonneg k) (uniformCoeff_sum k) (fun i => (hm i).2)⟩

def wildCoeff (r : ℝ) (n : ℕ) := (1-r)*r^n

theorem wildCoeff_nonneg (hr : r ∈ Ico (0:ℝ) 1) (n : ℕ) : 0 ≤ wildCoeff r n :=
  mul_nonneg (sub_nonneg.mpr hr.2.le) (pow_nonneg hr.1 n)

theorem wildCoeff_sum (hr : r ∈ Ico (0:ℝ) 1) : HasSum (wildCoeff r) 1 := by
  have hs := (hasSum_geometric_of_abs_lt_one ((abs_of_nonneg hr.1).trans_lt hr.2)).mul_left (1-r)
  rwa [mul_inv_cancel₀ (sub_pos.mpr hr.2).ne'] at hs

def wildCurve (b : Angular) (μ : Measure Velocity) (t : ℝ) :=
  mixture (wildCoeff (1-exp (-b.mass*t))) (wildTerm b μ)

theorem wild_time (hb : b.Cutoff) (ht : 0 ≤ t) : 1-exp (-b.mass*t) ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb.mass_pos.le) ht)),sub_lt_self _ (exp_pos _)⟩

theorem wild_prob [IsProbabilityMeasure μ] (hb : b.Cutoff) (ht : 0 ≤ t) :
    IsProbabilityMeasure (wildCurve b μ t) :=
  mixture_prob (wildCoeff_nonneg (wild_time hb ht)) (wildCoeff_sum (wild_time hb ht))
    (wildTerm_prob hb)

theorem LaplaceBound.wild [IsProbabilityMeasure μ] (hμ : LaplaceBound μ B)
    (hb : b.Cutoff) (ht : 0 ≤ t) : LaplaceBound (wildCurve b μ t) B :=
  LaplaceBound.mixture (wildCoeff_nonneg (wild_time hb ht)) (wildCoeff_sum (wild_time hb ht))
    (hμ.wildTerm hb)

end FengWangKac.Boltzmann
