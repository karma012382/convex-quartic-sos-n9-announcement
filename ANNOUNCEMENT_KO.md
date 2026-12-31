# 변수가 9개 이하인 볼록 동차 4차식은 제곱합이다

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 2026년 12월 31일

**정리.** 실수 변수가 n ≤ 9개인 볼록 동차 4차식은 모두 이차 동차식들의 제곱합이다. 따라서 변수가 몇 개이든 볼록 동차 4차식을 9차원 이하의 부분공간에 제한하면 제곱합이 된다.

볼록하지만 제곱합이 아닌 동차 4차식이 처음 나타나는 변수 수를 n₄라 하자. 위 정리에서 n₄ ≥ 10이다. TheNitromeFan이 공개한 60변수 예 [5]와 합치면 다음을 얻는다.

**10 ≤ n₄ ≤ 60.**

n₄는 실제 경계다. f(x)가 볼록하고 제곱합이 아니면 변수를 하나 늘린 f(x) + t⁴도 그렇다. 따라서 n₄ 이상의 모든 변수 수에 그런 식이 있다. 볼록 조건은 꼭 필요하다. 4변수에는 음이 아니지만 제곱합이 아닌 4차식이 있기 때문이다 [6].

## 검증 상태

| 변수 수 | 검증 |
|---|---|
| n ≤ 6 | Lean 4로 증명했고 독립 커널 Nanoda로 다시 확인했다. 만든 것과 다른 AI 모델로 진행한 별도의 내부 감사도 통과했다. n ≤ 5는 공개되어 있다 [4]. |
| 7 ≤ n ≤ 9 | 글로 쓴 증명과 정확한 정수 증서가 있다. 둘 다 별도의 내부 감사를 통과했고, 감사는 증명을 만든 것과 다른 AI 모델로 했다. 이 범위는 Lean으로 형식화하지 않았다. |

상계 60은 [5]의 컴퓨터 보조 정확 증서에 근거한다.

## 배경

Parrilo는 2007년에 모든 볼록 동차식이 제곱합인지 물었다. Blekherman [2]은 4차 이상의 고정된 짝수 차수마다 변수가 충분히 많으면 제곱합이 아닌 볼록 동차식이 있음을 증명했다. Saunderson [3]은 272변수 4차식으로 구체적인 예를 제시했다. 반대 방향에서는 El Khadir [1]가 4변수 볼록 동차 4차식이 제곱합임을 증명했고, [4]가 5변수를 해결했다.

## 내용 확정 해시

n ≤ 6의 Lean 4·Nanoda 묶음과 7 ≤ n ≤ 9의 증명문·정수 증서·검산기 묶음을 각각 별도 압축 파일로 확정했다. 두 파일 모두 아직 공개하지 않았다. 아래 두 값은 각 묶음마다 서로 다른 32바이트 비밀 난수 뒤에 해당 파일의 바이트를 이어 붙여 계산한 SHA-256이다. 독립 봉인되어 있으므로 추후 어느 한쪽만 먼저 공개하더라도 발표 뒤 내용이 바뀌지 않았음을 개별적으로 검증할 수 있다.

- n ≤ 6 (Lean 4 + Nanoda 묶음): `216c5a309682c90c986fc4c85b8235c0b65ac287b0448d4a97b60e528e1f445e`
- 7 ≤ n ≤ 9 (증명문·정수 증서·검산기 묶음): `14d7794150cbacd1928d0d55e22e7eb6f0febf0ef92cedbc66152f9c0b8d70d2`

## 참고문헌

1. B. El Khadir, *On Sum of Squares Representation of Convex Forms and Generalized Cauchy–Schwarz Inequalities*, [arXiv:1909.07546](https://arxiv.org/abs/1909.07546).
2. G. Blekherman, *Convex Forms that are not Sums of Squares*, [arXiv:0910.0656](https://arxiv.org/abs/0910.0656).
3. J. Saunderson, *A convex form that is not a sum of squares*, [arXiv:2105.08432](https://arxiv.org/abs/2105.08432).
4. K. Kim, *Sums of Squares for Convex Quinary Quartics and Ternary Octics*, v1.0.2, 2026년 12월 30일, [doi:10.5281/zenodo.25673474](https://doi.org/10.5281/zenodo.25673474), [GitHub](https://github.com/karma012382/convex-forms-sos-54-38-lean4-v1).
5. TheNitromeFan, *convex-quartic-search*, 2026년 12월 30일(UTC), [GitHub](https://github.com/TheNitromeFan/convex-quartic-search), 커밋 5408b19.
6. D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32 (1888), 342–350.

AI 활용 고지. 증명 탐색, 정확 검산, Lean 4 형식화, 초안 작성에 대규모 언어 모델(Claude Opus, Gemini, GPT/Codex)을 사용했다. 연구를 지휘하고 모든 결과를 검토했으며 내용에 전적인 책임을 진다 (reviewed all results, and take full responsibility).
