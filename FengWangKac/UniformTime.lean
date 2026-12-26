import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From finite-time to uniform-in-time entropy bounds

The final argument in Section 6 of Feng and Wang, arXiv:2612.05077v1.
The cutoff argument uses the finite-time bound and the entropy comparison
lemma. We also give scalar reductions for the comparison lemma. The constants
in the conclusion are chosen before the particle count and the entropy
trajectory. In particular they are uniform in both.
-/

namespace FengWangKac

open Real

/-- Balance the two errors in the Maxwellian entropy estimate after Grönwall.
The radius is `t^(1/5)` at positive time. At time zero, radius one suffices. -/
theorem maxwellianRelaxationBound {A c t g : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (ht : 0 ≤ t)
    (hR : ∀ R : ℝ, 0 < R →
      g ≤ A * exp (-c * (t / R ^ 3)) + A * exp (-c * R ^ 2)) :
    g ≤ 2 * A * exp (-c * t ^ (2 / 5 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht
  · have h := hR 1 zero_lt_one
    simp only [zero_div, mul_zero, Real.exp_zero, one_pow, mul_one] at h
    rw [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0), mul_zero, Real.exp_zero, mul_one]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)
    linarith [mul_le_mul_of_nonneg_left he hA]
  let R := t ^ (1 / 5 : ℝ)
  have hpos : 0 < R := Real.rpow_pos_of_pos ht _
  have hfifth : R ^ 5 = t := by
    unfold R
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hsq : R ^ 2 = t ^ (2 / 5 : ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hbalance : t / R ^ 3 = R ^ 2 := by
    rw [div_eq_iff (by positivity), ← pow_add]
    exact hfifth.symm
  have h := hR R hpos
  rw [hbalance, hsq] at h
  exact h.trans_eq (by ring)

/-- Transfer the Maxwellian entropy decay to a bound on the sum of the two
Rényi divergences `S`, using Pinsker and the power estimate of Section 6. -/
theorem renyiDecayOfRelaxation {g D S t A c K θ : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hg : g ≤ A * exp (-c * t ^ (2 / 5 : ℝ)))
    (hpinsker : D ≤ √(2 * g)) (hpower : S ≤ K * D ^ θ) :
    S ≤ K * (√(2 * A)) ^ θ * exp (-(c * θ / 2) * t ^ (2 / 5 : ℝ)) := by
  have hdist : D ≤ √(2 * A) * exp ((-c * t ^ (2 / 5 : ℝ)) / 2) := by
    calc
      D ≤ √(2 * g) := hpinsker
      _ ≤ √(2 * (A * exp (-c * t ^ (2 / 5 : ℝ)))) := Real.sqrt_le_sqrt (by gcongr)
      _ = _ := by rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.exp_half]
  refine hpower.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD hdist hθ) hK).trans_eq ?_)
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- Scalar part of the entropy comparison lemma. Here `M` is the entropy
relative to the Maxwellian product, `P` and `Q` are the two Rényi divergences,
and `A` and `B` are the change-of-reference factors. -/
theorem entropyComparisonOfRenyiDecay {A B K c : ℝ} {H M P Q : ℝ → ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hH : ∀ s, 0 ≤ s → 0 ≤ H s)
    (hP : ∀ s, 0 ≤ s → 0 ≤ P s) (hQ : ∀ s, 0 ≤ s → 0 ≤ Q s)
    (hto : ∀ s, 0 ≤ s → M s ≤ B * H s + P s)
    (hfrom : ∀ t, 0 ≤ t → H t ≤ A * M t + Q t)
    (hcontract : ∀ s t, 0 ≤ s → s ≤ t → M t ≤ M s)
    (hdecay : ∀ t, 0 ≤ t → P t + Q t ≤ K * exp (-c * t ^ (2 / 5 : ℝ)))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    H t ≤ max (A * B) ((A + 1) * K) * H s +
      max (A * B) ((A + 1) * K) * exp (-c * s ^ (2 / 5 : ℝ)) := by
  have ht := hs.trans hst
  let E := exp (-c * s ^ (2 / 5 : ℝ))
  have hplus : P s ≤ K * E := (le_add_of_nonneg_right (hQ s hs)).trans (hdecay s hs)
  have hminus : Q t ≤ K * E := by
    refine (le_add_of_nonneg_left (hP t ht)).trans ((hdecay t ht).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow hs hst (by norm_num)) (neg_nonpos.mpr hc))) hK
  have hM : M t ≤ B * H s + K * E :=
    (hcontract s t hs hst).trans ((hto s hs).trans (add_le_add le_rfl hplus))
  calc
    H t ≤ A * M t + Q t := hfrom t ht
    _ ≤ A * (B * H s + K * E) + K * E := add_le_add (mul_le_mul_of_nonneg_left hM hA) hminus
    _ = A * B * H s + (A + 1) * K * E := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH s hs))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Up to the switching time, the finite-time estimate is at most
`C exp (-(log N)/2)`, i.e. `C / √N`. -/
theorem finiteTimeRateBeforeCutoff {C n t : ℝ} (hC : 0 < C) (hn : 1 ≤ n)
    (ht : t ≤ √(log n) / (2 * C)) :
    C / n * exp (C * t * √(log n)) ≤ C * exp (-(log n) / 2) := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hcut : C * t * √(log n) ≤ log n / 2 := by
    calc
      C * t * √(log n) ≤ C * (√(log n) / (2 * C)) * √(log n) := by gcongr
      _ = (√(log n)) ^ 2 / 2 := by field_simp
      _ = log n / 2 := by rw [Real.sq_sqrt (Real.log_nonneg hn)]
  calc
    C / n * exp (C * t * √(log n)) ≤ C / n * exp (log n / 2) := by gcongr
    _ = C * (exp (log n / 2) / exp (log n)) := by rw [Real.exp_log hn']; ring
    _ = C * exp (-(log n) / 2) := by rw [← Real.exp_sub]; ring_nf

-- The additive slack covers small particle counts with 0 ≤ log N ≤ 1.
private theorem shortTimeDecay {x d : ℝ} (hx : 0 ≤ x) (hd : d ≤ 1 / 2) :
    exp (-x / 2) ≤ exp (1 / 2) * exp (-d * x ^ (1 / 5 : ℝ)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hroot : x ^ (1 / 5 : ℝ) ≤ x + 1 := by
    rcases le_total x 1 with h | h
    · exact (Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 5)).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le h (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans
        (by linarith)
  have h := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hx (1 / 5 : ℝ))
  linarith

-- Evaluating the comparison error at s = √x / (2C) gives the exponent 1/5.
private theorem comparisonDecay {x C c d : ℝ} (hx : 0 ≤ x) (hC : 0 < C)
    (hd : d ≤ c / (2 * C) ^ (2 / 5 : ℝ)) :
    exp (-c * (√x / (2 * C)) ^ (2 / 5 : ℝ)) ≤ exp (-d * x ^ (1 / 5 : ℝ)) := by
  rw [Real.exp_le_exp, Real.div_rpow (Real.sqrt_nonneg _) (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hx,
    show (1 / 2 : ℝ) * (2 / 5) = 1 / 5 by norm_num]
  have h := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hx (1 / 5 : ℝ))
  convert neg_le_neg h using 1 <;> ring

/-- A finite-time estimate and a comparison at earlier times imply a uniform
entropy bound. The two prefactors `C` and `B` and the decay rate `c` may differ.
Here `H` represents the normalized relative entropy for one particle count. -/
theorem uniformTimeEntropyBound {C B c : ℝ} (hC : 0 < C) (hB : 0 < B) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ H : ℝ → ℝ,
      (∀ t, 0 ≤ t → H t ≤ C / N * exp (C * t * √(log N))) →
      (∀ s t, 0 ≤ s → s ≤ t → H t ≤ B * H s + B * exp (-c * s ^ (2 / 5 : ℝ))) →
      ∀ t, 0 ≤ t → H t ≤ K * exp (-d * (log N) ^ (1 / 5 : ℝ)) := by
  let d : ℝ := min (1 / 2) (c / (2 * C) ^ (2 / 5 : ℝ))
  let A := C * exp (1 / 2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + (B * A + B), by positivity, d, by unfold d; positivity, ?_⟩
  intro N hN H hfinite hcompare t ht
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hx := Real.log_nonneg hn
  let s := √(log N) / (2 * C)
  have hs : 0 ≤ s := by unfold s; positivity
  let E := exp (-d * (log N) ^ (1 / 5 : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hshort (u : ℝ) (hu : 0 ≤ u) (hus : u ≤ s) : H u ≤ A * E := by
    calc
      H u ≤ C / N * exp (C * u * √(log N)) := hfinite u hu
      _ ≤ C * exp (-(log N) / 2) := finiteTimeRateBeforeCutoff hC hn hus
      _ ≤ C * (exp (1 / 2) * E) :=
        mul_le_mul_of_nonneg_left (shortTimeDecay hx (min_le_left _ _)) hC.le
      _ = A * E := (mul_assoc _ _ _).symm
  rcases le_total t s with h | h
  · exact (hshort t ht h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE.le)
  · have hdecay : exp (-c * s ^ (2 / 5 : ℝ)) ≤ E :=
      comparisonDecay hx hC (min_le_right _ _)
    calc
      H t ≤ B * H s + B * exp (-c * s ^ (2 / 5 : ℝ)) := hcompare s t hs h
      _ ≤ B * (A * E) + B * E :=
        add_le_add (mul_le_mul_of_nonneg_left (hshort s hs le_rfl) hB.le)
          (mul_le_mul_of_nonneg_left hdecay hB.le)
      _ = (B * A + B) * E := by ring
      _ ≤ (A + (B * A + B)) * E :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hE.le

/-- Block argument for the marginal estimate in Section 1. Here `F j` is the
unnormalized entropy of a `j`-particle marginal. Superadditivity on disjoint
blocks of size `k` gives the coefficient `4k` without requiring `k ∣ N`. -/
theorem marginalPinskerOfSuperadditivity {F : ℕ → ℝ} {N k : ℕ} {D : ℝ}
    (hk : 0 < k) (hkN : k ≤ N) (hF : ∀ i, i ≤ N → 0 ≤ F i)
    (hsuper : ∀ i j, i + j ≤ N → F i + F j ≤ F (i + j))
    (hpinsker : D ≤ √(2 * F k)) :
    D ≤ √(4 * k * ((N : ℝ)⁻¹ * F N)) := by
  have blocks (l : ℕ) (hl : l * k ≤ N) : (l : ℝ) * F k ≤ F (l * k) := by
    induction l with
    | zero => simpa using hF 0 (Nat.zero_le _)
    | succ l ih =>
      rw [Nat.succ_mul] at hl ⊢
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih ((Nat.le_add_right _ _).trans hl)) le_rfl).trans (hsuper _ _ hl)
  let m := N / k
  have hm : m * k ≤ N := Nat.div_mul_le_self N k
  have htotal : (m : ℝ) * F k ≤ F N := by
    have he := Nat.add_sub_of_le hm
    have h := hsuper (m * k) (N - m * k) he.le
    rw [he] at h
    exact (blocks m hm).trans ((le_add_of_nonneg_right (hF _ (Nat.sub_le _ _))).trans h)
  have hcard : N ≤ 2 * k * m := by
    have hk' : k ≤ k * m := by simpa using Nat.mul_le_mul_left k (Nat.div_pos hkN hk)
    calc
      N = N % k + k * m := (Nat.mod_add_div N k).symm
      _ ≤ k * m + k * m := Nat.add_le_add_right ((Nat.mod_lt N hk).le.trans hk') _
      _ = 2 * k * m := by ring
  have hn : (0 : ℝ) < N := by exact_mod_cast hk.trans_le hkN
  refine hpinsker.trans (Real.sqrt_le_sqrt ?_)
  rw [← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ hn]
  calc
    2 * F k * N ≤ 2 * F k * (2 * (k : ℝ) * m) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by have := hF k hkN; positivity)
    _ = 4 * k * ((m : ℝ) * F k) := by ring
    _ ≤ 4 * k * F N := mul_le_mul_of_nonneg_left htotal (by positivity)

/-- Scalar conversion of an entropy estimate to a marginal estimate, given the
superadditivity and Pinsker bound in the corollary of Section 1. -/
theorem marginalRateOfEntropyBound {K x H D : ℝ} {k : ℕ}
    (hK : 0 ≤ K) (hH : H ≤ K * exp x) (hD : D ≤ √(4 * k * H)) :
    D ≤ 2 * √K * √(k : ℝ) * exp (x / 2) := by
  calc
    D ≤ √(4 * k * H) := hD
    _ ≤ √(4 * k * (K * exp x)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH (by positivity))
    _ = 2 * √K * √(k : ℝ) * exp (x / 2) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * k),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hK, ← Real.exp_half,
        show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      ring

/-- The finite-time marginal estimate with explicit constants. -/
theorem finiteTimeMarginalBound {C H D t : ℝ} {N k : ℕ} (hC : 0 ≤ C)
    (hH : H ≤ C / N * exp (C * t * √(log N))) (hD : D ≤ √(4 * k * H)) :
    D ≤ 2 * √C * √((k : ℝ) / N) * exp (C * t * √(log N) / 2) := by
  refine (marginalRateOfEntropyBound (by positivity) hH hD).trans_eq ?_
  rw [Real.sqrt_div hC, Real.sqrt_div (Nat.cast_nonneg k)]
  ring

/-- The two supremum estimates of Section 6 under the finite-time estimate,
entropy comparison, and the marginal Pinsker estimate. The marginal rate
has half the decay exponent because Pinsker takes a square root. -/
theorem uniformTimeEntropySup {C B c : ℝ} (hC : 0 < C) (hB : 0 < B) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ H : ℝ → ℝ,
      (∀ t, 0 ≤ t → H t ≤ C / N * exp (C * t * √(log N))) →
      (∀ s t, 0 ≤ s → s ≤ t → H t ≤ B * H s + B * exp (-c * s ^ (2 / 5 : ℝ))) →
      sSup (H '' Set.Ici 0) ≤ K * exp (-d * (log N) ^ (1 / 5 : ℝ)) ∧
      ∀ (k : ℕ) (D : ℝ → ℝ), (∀ t, 0 ≤ t → D t ≤ √(4 * k * H t)) →
        sSup (D '' Set.Ici 0) ≤
          2 * √K * √(k : ℝ) * exp (-(d / 2) * (log N) ^ (1 / 5 : ℝ)) := by
  obtain ⟨K, hK, d, hd, hbound⟩ := uniformTimeEntropyBound hC hB hc
  refine ⟨K, hK, d, hd, ?_⟩
  intro N hN H hfinite hcompare
  have h := hbound hN H hfinite hcompare
  constructor
  · apply csSup_le (Set.nonempty_Ici.image H)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · intro k D hD
    apply csSup_le (Set.nonempty_Ici.image D)
    rintro _ ⟨t, ht, rfl⟩
    refine (marginalRateOfEntropyBound hK.le (h t ht) (hD t ht)).trans_eq ?_
    ring_nf

end FengWangKac
