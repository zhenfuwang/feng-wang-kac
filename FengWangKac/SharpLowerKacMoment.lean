import FengWangKac.SharpLowerAdditive

/-! # The one-label moment identity for the particle system -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

def particleSource (hn : 2 ≤ n) (P : ℝ → Configuration n → ℝ)
    (K : Velocity × Velocity → ℝ) (t : ℝ) :=
  ((n:ℝ)-1) * pairValue hn (P t) K

theorem Control.initial (h : Control l L D p M J u) (s : Sample u) :
    Bounds l L D p M (s.P 0) (u 0) :=
  h.window.bounds s.pos s.P s.weak s.initial 0 ⟨le_rfl,zero_le_one⟩

theorem Control.finite (h : Control l L D p M J u) (s : Sample u) :
    FiniteEnergy s.density := by
  have h₀ := h.initial s
  exact finite_energy (lt_min h.window.lower zero_lt_one)
    (zero_lt_one.trans (envelopeCost_gt_one _ h.window.upper)) s.pos
    (solution_envelope h.window.lower h.window.upper h₀.profile h₀.cont s.pos s.weak
      s.initial s.time.1)

/-- The weak form multiplied by n, leaving the exact factor n-1 on the right. -/
theorem Control.particle (h : Control l L D p M J u) (s : Sample u) (ha : Admissible φ)
    (i : Fin s.n) :
    IntegrableOn (particleSource s.size s.P (weakKernel φ)) (Ioc 0 s.t) ∧
    (s.n:ℝ) * (labelValue s.density φ i - mean (u 0) φ) =
      ∫ r in Ioc 0 s.t, particleSource s.size s.P (weakKernel φ) r := by
  obtain ⟨C,_,hk⟩ := ha.kernel
  have h₀ := h.initial s
  have hs := (h.finite s).additive ha (h.bounds s).law.exchangeable i
  let s₀ : Sample u := {s with t := 0, time := ⟨le_rfl,zero_le_one⟩}
  have hi := (h.finite s₀).additive ha h₀.law.exchangeable i
  have he : labelValue (s.P 0) φ i = mean (u 0) φ := by
    refine Eq.trans (integral_congr_ae ?_) (product_value h₀.profile.toPositiveDensity
      ha.smooth.continuous.measurable i)
    filter_upwards [s.initial] with V hv
    rw [hv]
  let Y := fun r V => kacGenerator (testSum φ) V * s.P r V
  have hd (r) (hr : r ∈ Ioc 0 s.t) :
      Integrable (Y r) ∧ (∫ V, |Y r V|) ≤ ((s.n:ℝ)-1) * (1+C^2*J) ∧
      (∫ V, Y r V) = particleSource s.size s.P (weakKernel φ) r := by
    let z : Sample u := {s with t := r, time := ⟨hr.1.le,hr.2.trans s.time.2⟩}
    exact (h.bounds z).generator s.size (h.hardy z) hk.test
  obtain ⟨hj,ht⟩ := extended_weak s.weak s.time.1 (testSum_smooth ha.smooth) hi.1 hs.1
    (B := ((s.n:ℝ)-1) * (1+C^2*J)) (fun r hr => ⟨(hd r hr).1,(hd r hr).2.1⟩)
  have hu : (fun r => ∫ V, Y r V) =ᵐ[volume.restrict (Ioc 0 s.t)]
      particleSource s.size s.P (weakKernel φ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (hd r hr).2.2
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le s.time.1).mp hj).congr hu,?_⟩
  rw [← integral_congr_ae hu,mul_sub,← he]
  rw [intervalIntegral.integral_of_le s.time.1] at ht
  exact sub_eq_iff_eq_add'.mpr (hs.2.symm.trans (ht.trans (congrArg (· + _) hi.2)))

end FengWangKac.Sharp.Lower
