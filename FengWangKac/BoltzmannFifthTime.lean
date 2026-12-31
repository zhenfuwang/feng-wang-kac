import FengWangKac.BoltzmannFifthAction

/-! # Integrated coercivity of the fifth moment test along the master equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

theorem expect_continuous (hz : Chain b γ f I Z) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hl : TestBound G L) : ContinuousOn (fun s => expect (Z n s) G) (Icc 0 t) := by
  obtain ⟨_,_,hw⟩ := hz.equation
  have he s (hs : 0 ≤ s) := full_identity (hw n hn) (fun _ => hz.full_law hn)
    hz.first hz.soft hs hl.smooth (lip_of_test hl) hl.value
  have hc := intervalIntegral.continuousOn_primitive_interval' (he t ht).1 left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  refine (hc.add (continuousOn_const (c := expect (Z n 0) G))).congr fun s hs => ?_
  exact sub_eq_iff_eq_add.mp (he s hs.1).2

def budget5 (b : Angular) (f : Velocity → ℝ) (I t : ℝ) :=
  64 * (t*allowance f I + 2*initial5 f / b.betaTwo)

theorem masked_integral (hz : Chain b γ f I Z)
    (h₂ : Integrable (fun v => ‖v‖^2 * f v))
    (h₅ : Integrable (fun v => fifth v * f v))
    (hn : 2 ≤ n) (ht : 0 ≤ t) (m : ℕ) :
    Expected (volume.restrict (Ioc 0 t)) (fun s => expect (Z n s) (mask m * kept γ))
      (n * budget5 b f I t) := by
  obtain ⟨_,_,hw⟩ := hz.equation
  obtain ⟨_,hl⟩ := test (show 0 < n by omega) m
  obtain ⟨_,hk⟩ := kept_test (show 0 < n by omega) γ m
  have he := full_identity (hw n hn) (fun _ => hz.full_law hn)
    hz.first hz.soft ht hl.smooth (lip_of_test hl) hl.value
  have hI : IntegrableOn (fun s => expect (Z n s) (mask m * kept γ)) (Ioc 0 t) volume :=
    ((expect_continuous hz hn ht hk).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hI,?_⟩
  have h₀ := initial_bound hz h₅ hn m
  have ht' : 0 ≤ expect (Z n t) (probe5 m) := integral_nonneg_of_ae
    ((hz.full_law hn ht).nonneg.mono fun V hV => mul_nonneg (probe5_range m V).1 hV)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp he.1
  have hc := integrableOn_const (s := Ioc 0 t) (μ := volume)
    (C := (n:ℝ)*allowance f I) measure_Ioc_lt_top.ne
  have hu := integral_mono_ae hi ((hc.sub (hI.div_const 64)).const_mul (b.betaTwo / 2))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => action5 hz h₂ hn hs.1.le m)
  have hd : expect (Z n t) (probe5 m) - expect (Z n 0) (probe5 m) =
      ∫ s in (0:ℝ)..t, ParticleFI.Marginal.action b γ (Z n s) (probe5 m) := he.2
  rw [intervalIntegral.integral_of_le ht] at hd
  simp only [Pi.sub_apply] at hu
  rw [← hd,integral_const_mul,integral_sub hc (hI.div_const 64),integral_div,
    setIntegral_const,Real.volume_real_Ioc_of_le ht,sub_zero,smul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ b.second_pos
  unfold budget5
  rw [mul_left_comm b.betaTwo,mul_left_comm b.betaTwo,mul_add,mul_div_cancel₀ _ b.second_pos.ne']
  linarith only [hu,h₀,ht']

end Late
end FengWangKac.Boltzmann
