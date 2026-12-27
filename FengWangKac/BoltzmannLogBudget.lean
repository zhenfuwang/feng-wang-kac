import FengWangKac.BoltzmannLogRadius

/-! # The entropy source and cutoff-uniform production bound for the logarithmic rate -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def logSource (b : Angular) (γ L a T : ℝ) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  256/(n:ℝ) * informationBound b γ L (logRadius a n) (freeze u T t)

theorem LogSolution.source_bound (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hn : 2 ≤ n) :
    Expected (volume.restrict (Ioc 0 T)) (logSource b γ L a T u n)
      ((256 * informationCost b γ L c C a A T * (1+4/a)^4 * (1+log (n:ℝ))^4) / n) := by
  have hn' : 1 ≤ n := by omega
  have ha := hu.initial.bounds.decay
  have he := hu.information_time hγ hb (logRadius_one ha hn')
  refine (he.scale (by positivity : (0:ℝ) ≤ 256/n)).trans (le_of_eq ?_)
  rw [logRadius_power ha hn']
  ring

theorem log_budget (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hA : 0 < A) :
    ∃ B ≥ 1, ∀ {u : ℝ → Velocity → ℝ} {T : ℝ}, LogSolution b γ u T c C a A L →
      ∀ {n : ℕ}, 2 ≤ n →
      ProductionBudget b γ u T (tailLevel C a) n (fun _ => B) (logSource b γ L a T u n) := by
  obtain ⟨P,hP,hs⟩ := small_changes hc hC ha hl hγ hb (tailLevel_pos hC ha).le
  have hm := fourthConstant_nonneg b γ c C ha hA
  have hB : 1 ≤ P + 6*fourthConstant b γ c C a A + 1 :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨_,hB,?_⟩
  intro u T hu n hn
  have hi := (hu.source_bound hγ hb hn).integrable
  refine ⟨intervalIntegrable_const,(intervalIntegrable_iff_integrableOn_Ioc_of_le hu.time).mpr hi,
    fun _ _ => hB,fun t _ => mul_nonneg (by positivity)
      (informationBound_nonneg b γ L (sqrt_nonneg _) (hu.frozen_slice t).density),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro ε he x hx k
  let U := smallDeflection 1
  let W := cutoff b γ ε
  have h := he.part hγ
  have h₁ := U.part h
  have h₂ := U.compl.part h
  have hS := lowEnergy_sector (tailLevel C a) n
  have hf := hu.slice t (Ioc_subset_Icc_self ht)
  have hF := hx.entropy hS hf.density hf.bounds
  have hv := hs hf h₁ (smallDeflection_support W) hn hx k
  have hw := hf.large_logarithmic hγ hb hn hx.symmetric hF
    (ε := ε) (h₂.finite_of_bounds hf.density hf.bounds hS hx k).log_production
  rw [production_split (U.partition W) h₁ h₂ hf.density hf.bounds hS hx k,
    add_sub_cancel_right,add_mul,add_assoc,logSource,freeze_eq u (Ioc_subset_Icc_self ht)]
  exact add_le_add hv hw

end FengWangKac.Boltzmann
